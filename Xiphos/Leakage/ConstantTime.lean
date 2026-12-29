module

@[expose] public section

/-!
# Formal constant-time leakage semantics

Defines a shallow Barthe–Almeida–EasyCrypt-CT leakage monad `CTComp α := α × Trace`, where
`Trace := List LeakEvent` records branches, buffer-tagged memory accesses, and tagged operations.
All definitions are computable and require no Mathlib imports.

## Scope and limitations

`CTComp` is a **shallow trace model** for verifying algorithmic control-flow, indexing, and
selection structure composed with explicit external trusted leaf-primitive constant-time contracts.
It tracks **only explicitly emitted `LeakEvent`s** (`branchIf`, `memLoad`, `emit`, `fixedLoop`).
It is **not** a bytecode, AST, or compiler verifier: it cannot detect secret-dependent branches
inside pure Lean/Gallina expressions passed to `CTComp.pure`, `IsCT.map`, `IsCT.ctSelect`,
`IsCT.ctEq`, or `IsCT.ctAndCT` (see `isCT_pure_accepts_secret_branch`), nor can it detect branches,
spills, or variable-time instructions introduced during Rust/LLVM compilation. Compiled-binary
constant-time behavior is audited externally by the 15-configuration LLVM IR taint audit and
Apple Silicon M5 Ultra `dudect`/`DIT` harnesses.

## Core definitions and laws

* Events: `BufferId`, `LeakEvent` (`branch`, `memAccess`, `varTimeOp`), `Trace`, and `CTComp`.
* Primitives: `ctSelect`, `ctSelectComp`, `branchIf`, `memLoad` / `memLoadFn`, `fixedLoop`,
  `ctEq`, `ctAndCT`, and `ctEqBytes`.
* Non-interference predicate `IsCT f := ∀ pub sec₁ sec₂, (f pub sec₁).2 = (f pub sec₂).2`,
  canonical trace extractor `publicTrace`, compositional closure laws, and negative witness
  criteria (`not_isCT_of_trace_ne`, `not_isCT_of_branch_diff`, `not_isCT_of_mem_event_diff`).
-/

namespace Xiphos.Leakage

/-! ## Leakage events, traces, and the `CTComp` monad -/

/-- Identifier distinguishing separate memory buffers so equal offsets in distinct buffers do not
alias in leakage traces. -/
abbrev BufferId : Type := Nat

/-- Observable side-channel event emitted during instrumented execution. -/
inductive LeakEvent where
  /-- Control-flow branch taken on Boolean condition `b`. -/ | branch (b : Bool)
  /-- Memory load or store targeting buffer `buf` at offset or index `offset`. -/
  | memAccess (buf : BufferId) (offset : Nat)
  /-- Tagged operation with public or input-dependent timing cost `cost`. -/
  | varTimeOp (tag : Nat) (cost : Nat)
  deriving DecidableEq, Repr

/-- Chronological execution leakage trace. -/
abbrev Trace : Type := List LeakEvent
/-- Instrumented constant-time computation pairing a return value with its leakage trace. -/
abbrev CTComp (α : Type) : Type := α × Trace

namespace CTComp

/-- Pure computation emitting the empty trace `[]`. -/
def pure {α : Type} (a : α) : CTComp α := (a, [])
/-- Monadic bind concatenating leakage traces in execution order. -/
def bind {α β : Type} (c : CTComp α) (f : α → CTComp β) : CTComp β :=
  let r := f c.1; (r.1, c.2 ++ r.2)
/-- Extract the computed value, discarding the leakage trace. -/
def run {α : Type} (c : CTComp α) : α := c.1
/-- Extract the leakage trace, discarding the computed value. -/
def leak {α : Type} (c : CTComp α) : Trace := c.2

/-- `Monad` instance for `CTComp` accumulating traces left-to-right. -/
instance instMonad : Monad CTComp where
  pure := CTComp.pure
  bind := CTComp.bind

/-- `LawfulMonad` instance for `CTComp` (list-append monoid laws). -/
instance instLawfulMonad : LawfulMonad CTComp := LawfulMonad.mk'
  (id_map := fun c => by cases c; simp [Functor.map, CTComp.bind, CTComp.pure])
  (pure_bind := fun _ _ => by simp [Pure.pure, Bind.bind, CTComp.pure, CTComp.bind])
  (bind_assoc := fun _ _ _ => by simp [Bind.bind, CTComp.bind, List.append_assoc])

section Simp
variable {α β : Type}

/-- Value projection of `pure a` is `a`. -/
@[simp] theorem pure_fst (a : α) : (pure a).1 = a := rfl
/-- Trace projection of `pure a` is `[]`. -/
@[simp] theorem pure_snd (a : α) : (pure a).2 = [] := rfl
/-- Value projection of `bind c f` is `(f c.1).1`. -/
@[simp] theorem bind_fst (c : CTComp α) (f : α → CTComp β) : (bind c f).1 = (f c.1).1 := rfl
/-- Trace projection of `bind c f` is `c.2 ++ (f c.1).2`. -/
@[simp] theorem bind_snd (c : CTComp α) (f : α → CTComp β) : (bind c f).2 = c.2 ++ (f c.1).2 := rfl
/-- Value projection of `Bind.bind c f` is `(f c.1).1`. -/
@[simp] theorem mbind_fst (c : CTComp α) (f : α → CTComp β) : (c >>= f).1 = (f c.1).1 := rfl
/-- Trace projection of `Bind.bind c f` is `c.2 ++ (f c.1).2`. -/
@[simp] theorem mbind_snd (c : CTComp α) (f : α → CTComp β) : (c >>= f).2 = c.2 ++ (f c.1).2 := rfl
/-- Value projection of `Pure.pure a` is `a`. -/
@[simp] theorem mpure_fst (a : α) : (Pure.pure a : CTComp α).1 = a := rfl
/-- Trace projection of `Pure.pure a` is `[]`. -/
@[simp] theorem mpure_snd (a : α) : (Pure.pure a : CTComp α).2 = [] := rfl
/-- Value projection of `f <$> c` is `f c.1`. -/
@[simp] theorem map_fst (f : α → β) (c : CTComp α) : (f <$> c).1 = f c.1 := rfl
/-- Trace projection of `f <$> c` equals `c.2`. -/
@[simp] theorem map_snd (f : α → β) (c : CTComp α) : (f <$> c).2 = c.2 := by
  simp [Functor.map, CTComp.bind, CTComp.pure]
/-- `CTComp.run` agrees with `Prod.fst`. -/
@[simp] theorem run_eq_fst (c : CTComp α) : c.run = c.1 := rfl
/-- `CTComp.leak` agrees with `Prod.snd`. -/
@[simp] theorem leak_eq_snd (c : CTComp α) : c.leak = c.2 := rfl

end Simp

end CTComp

/-! ## Instrumented primitives -/

/-- Operation tag reserved for public loop-index markers in `fixedLoop`. -/
def loopIndexTag : Nat := 0
/-- Emit a single observable `LeakEvent`. -/
def emit (e : LeakEvent) : CTComp Unit := ((), [e])
/-- Emit a sequence of observable `LeakEvent`s. -/
def emitAll (t : Trace) : CTComp Unit := ((), t)

/-- Constant-time conditional select over already-evaluated values; emits **zero** branches. -/
def ctSelect {α : Type} (cond : Bool) (whenTrue whenFalse : α) : CTComp α :=
  (match cond with | true => whenTrue | false => whenFalse, [])
/-- Value projection of `ctSelect` matches Boolean conditional selection. -/
@[simp] theorem ctSelect_fst {α : Type} (cond : Bool) (whenTrue whenFalse : α) :
    (ctSelect cond whenTrue whenFalse).1 = (if cond then whenTrue else whenFalse) := by
  cases cond <;> rfl
/-- `ctSelect` emits the empty trace `[]`. -/
@[simp] theorem ctSelect_snd {α : Type} (cond : Bool) (whenTrue whenFalse : α) :
    (ctSelect cond whenTrue whenFalse).2 = [] := rfl

/-- Constant-time select over two computations: executes **both** unconditionally without branching. -/
def ctSelectComp {α : Type} (cond : Bool) (whenTrue whenFalse : CTComp α) : CTComp α :=
  (match cond with | true => whenTrue.1 | false => whenFalse.1, whenTrue.2 ++ whenFalse.2)
/-- Value projection of `ctSelectComp`. -/
@[simp] theorem ctSelectComp_fst {α : Type} (cond : Bool) (whenTrue whenFalse : CTComp α) :
    (ctSelectComp cond whenTrue whenFalse).1 = (if cond then whenTrue.1 else whenFalse.1) := by
  cases cond <;> rfl
/-- Trace projection of `ctSelectComp` concatenates both branches without a `.branch` event. -/
@[simp] theorem ctSelectComp_snd {α : Type} (cond : Bool) (whenTrue whenFalse : CTComp α) :
    (ctSelectComp cond whenTrue whenFalse).2 = whenTrue.2 ++ whenFalse.2 := rfl

/-- Secret-visible conditional branch emitting `.branch cond` and executing only the taken arm. -/
def branchIf {α : Type} (cond : Bool) (whenTrue whenFalse : CTComp α) : CTComp α :=
  let arm := match cond with | true => whenTrue | false => whenFalse
  (arm.1, LeakEvent.branch cond :: arm.2)
/-- Value projection of `branchIf`. -/
@[simp] theorem branchIf_fst {α : Type} (cond : Bool) (whenTrue whenFalse : CTComp α) :
    (branchIf cond whenTrue whenFalse).1 = (if cond then whenTrue.1 else whenFalse.1) := by
  cases cond <;> rfl
/-- Trace projection of `branchIf true`. -/
@[simp] theorem branchIf_true_snd {α : Type} (whenTrue whenFalse : CTComp α) :
    (branchIf true whenTrue whenFalse).2 = LeakEvent.branch true :: whenTrue.2 := rfl
/-- Trace projection of `branchIf false`. -/
@[simp] theorem branchIf_false_snd {α : Type} (whenTrue whenFalse : CTComp α) :
    (branchIf false whenTrue whenFalse).2 = LeakEvent.branch false :: whenFalse.2 := rfl

/-- Instrumented list lookup in buffer `buf` emitting `.memAccess buf idx`. -/
def memLoad {α : Type} (buf : BufferId) (table : List α) (idx : Nat) (default : α) : CTComp α :=
  (table.getD idx default, [LeakEvent.memAccess buf idx])
/-- Value projection of `memLoad`. -/
@[simp] theorem memLoad_fst {α : Type} (buf : BufferId) (table : List α) (idx : Nat)
    (default : α) : (memLoad buf table idx default).1 = table.getD idx default := rfl
/-- Trace projection of `memLoad`. -/
@[simp] theorem memLoad_snd {α : Type} (buf : BufferId) (table : List α) (idx : Nat)
    (default : α) : (memLoad buf table idx default).2 = [LeakEvent.memAccess buf idx] := rfl
/-- Instrumented total table lookup in buffer `buf` emitting `.memAccess buf idx.val`. -/
def memLoadFn {n : Nat} {α : Type} (buf : BufferId) (table : Fin n → α) (idx : Fin n) :
    CTComp α :=
  (table idx, [LeakEvent.memAccess buf idx.val])
/-- Value projection of `memLoadFn`. -/
@[simp] theorem memLoadFn_fst {n : Nat} {α : Type} (buf : BufferId) (table : Fin n → α)
    (idx : Fin n) : (memLoadFn buf table idx).1 = table idx := rfl
/-- Trace projection of `memLoadFn`. -/
@[simp] theorem memLoadFn_snd {n : Nat} {α : Type} (buf : BufferId) (table : Fin n → α)
    (idx : Fin n) : (memLoadFn buf table idx).2 = [LeakEvent.memAccess buf idx.val] := rfl

/-- Runs `body` for indices `0 .. k - 1` (`k ≤ n`), emitting only public loop indices. -/
def fixedLoopAux {α : Type} (n : Nat) (init : α) (body : Fin n → α → CTComp α) :
    (k : Nat) → k ≤ n → CTComp α
  | 0, _ => CTComp.pure init
  | k + 1, hk =>
    CTComp.bind (fixedLoopAux n init body k (Nat.le_of_succ_le hk)) fun acc =>
      CTComp.bind (emit (LeakEvent.varTimeOp loopIndexTag k)) fun _ =>
        body ⟨k, hk⟩ acc

/-- Fixed-bound loop iterating `i : Fin n` and emitting only public loop indices. -/
def fixedLoop {α : Type} (n : Nat) (init : α) (body : Fin n → α → CTComp α) : CTComp α :=
  fixedLoopAux n init body n (Nat.le_refl n)

/-- Pure value computed by `fixedLoopAux`, matching a left fold over `0 .. k - 1`. -/
def fixedLoopValAux {α : Type} (n : Nat) (init : α) (body : Fin n → α → α) :
    (k : Nat) → k ≤ n → α
  | 0, _ => init
  | k + 1, hk => body ⟨k, hk⟩ (fixedLoopValAux n init body k (Nat.le_of_succ_le hk))

/-- Pure value computed by `fixedLoopAux`, matching a left fold over `0 .. k - 1`. -/
theorem fixedLoopAux_fst {α : Type} (n : Nat) (init : α) (body : Fin n → α → CTComp α) :
    ∀ (k : Nat) (hk : k ≤ n),
      (fixedLoopAux n init body k hk).1 =
        fixedLoopValAux n init (fun i acc => (body i acc).1) k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [fixedLoopAux, fixedLoopValAux, CTComp.bind_fst, emit]
    rw [fixedLoopAux_fst n init body k (Nat.le_of_succ_le hk)]

/-- Value projection of `fixedLoop` agrees with the pure `Fin n` fold. -/
theorem fixedLoop_fst {α : Type} (n : Nat) (init : α) (body : Fin n → α → CTComp α) :
    (fixedLoop n init body).1 =
      fixedLoopValAux n init (fun i acc => (body i acc).1) n (Nat.le_refl n) :=
  fixedLoopAux_fst n init body n (Nat.le_refl n)

/-- Public trace of a fixed loop whose body emits a constant per-iteration trace `stepTrace i`. -/
def fixedLoopTraceAux (n : Nat) (stepTrace : Fin n → Trace) :
    (k : Nat) → k ≤ n → Trace
  | 0, _ => []
  | k + 1, hk =>
    fixedLoopTraceAux n stepTrace k (Nat.le_of_succ_le hk) ++
      (LeakEvent.varTimeOp loopIndexTag k :: stepTrace ⟨k, hk⟩)

/-- If `body i acc` always emits `stepTrace i`, then `fixedLoopAux` emits `fixedLoopTraceAux`. -/
theorem fixedLoopAux_snd_eq {α : Type} (n : Nat) (init : α)
    (body : Fin n → α → CTComp α) (stepTrace : Fin n → Trace)
    (hstep : ∀ i acc, (body i acc).2 = stepTrace i) :
    ∀ (k : Nat) (hk : k ≤ n),
      (fixedLoopAux n init body k hk).2 = fixedLoopTraceAux n stepTrace k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [fixedLoopAux, fixedLoopTraceAux, CTComp.bind_snd, emit, hstep, List.singleton_append]
    rw [fixedLoopAux_snd_eq n init body stepTrace hstep k (Nat.le_of_succ_le hk)]

/-- Constant-time equality predicate emitting **zero** secret branches. -/
def ctEq {α : Type} [DecidableEq α] (a b : α) : CTComp Bool := (decide (a = b), [])
/-- Value projection of `ctEq`. -/
@[simp] theorem ctEq_fst {α : Type} [DecidableEq α] (a b : α) :
    (ctEq a b).1 = decide (a = b) := rfl
/-- `ctEq` emits the empty trace `[]`. -/
@[simp] theorem ctEq_snd {α : Type} [DecidableEq α] (a b : α) : (ctEq a b).2 = [] := rfl

/-- Non-short-circuiting Boolean conjunction emitting zero branches. -/
def ctAndCT (a b : Bool) : CTComp Bool :=
  (match a, b with
   | true, true => true | true, false => false | false, true => false | false, false => false, [])
/-- Value projection of `ctAndCT` equals Boolean conjunction. -/
@[simp] theorem ctAndCT_fst (a b : Bool) : (ctAndCT a b).1 = (a && b) := by
  cases a <;> cases b <;> rfl
/-- `ctAndCT` emits the empty trace `[]`. -/
@[simp] theorem ctAndCT_snd (a b : Bool) : (ctAndCT a b).2 = [] := rfl

/-- Byte-wise constant-time equality over fixed length `len`, emitting only public loop indices. -/
def ctEqBytes {len : Nat} (a b : Vector UInt8 len) : CTComp Bool :=
  fixedLoop len true fun i acc => ctAndCT acc (decide (a[i.val] = b[i.val]))

/-- Prefix correctness of `ctEqBytes`: after `k` iterations, `acc = true` iff bytes `< k` match. -/
private theorem ctEqBytes_val_aux {len : Nat} (a b : Vector UInt8 len) :
    ∀ (k : Nat) (hk : k ≤ len),
      fixedLoopValAux len true (fun i acc => (ctAndCT acc (decide (a[i.val] = b[i.val]))).1)
        k hk = true ↔
      ∀ (j : Nat) (hj : j < k), a[j]'(Nat.lt_of_lt_of_le hj hk) = b[j]'(Nat.lt_of_lt_of_le hj hk)
  | 0, _ => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => rfl⟩
  | k + 1, hk => by
    have hprev := ctEqBytes_val_aux a b k (Nat.le_of_succ_le hk)
    rw [fixedLoopValAux, ctAndCT_fst, Bool.and_eq_true, decide_eq_true_eq, hprev]
    refine ⟨fun ⟨hp, hl⟩ j hj => if h : j = k then h ▸ hl
        else hp j (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj) h),
      fun hall => ⟨fun j hj => hall j (Nat.lt_succ_of_lt hj), hall k (Nat.lt_succ_self k)⟩⟩

/-- Value projection of `ctEqBytes` agrees exactly with `decide (a = b)`. -/
theorem ctEqBytes_fst {len : Nat} (a b : Vector UInt8 len) :
    (ctEqBytes a b).1 = decide (a = b) := by
  rw [ctEqBytes, fixedLoop_fst]
  have hiff :
      fixedLoopValAux len true (fun i acc => (ctAndCT acc (decide (a[i.val] = b[i.val]))).1)
        len (Nat.le_refl len) = true ↔ a = b := by
    rw [ctEqBytes_val_aux]; exact ⟨Vector.ext, fun h j _ => by subst h; rfl⟩
  cases h : fixedLoopValAux len true (fun i acc => (ctAndCT acc (decide (a[i.val] = b[i.val]))).1)
      len (Nat.le_refl len) <;> simp_all

/-- Leakage trace of `ctEqBytes` depends only on the public length `len`. -/
theorem ctEqBytes_snd {len : Nat} (a b : Vector UInt8 len) :
    (ctEqBytes a b).2 = fixedLoopTraceAux len (fun _ => []) len (Nat.le_refl len) :=
  fixedLoopAux_snd_eq len true _ (fun _ => []) (fun _ _ => rfl) len (Nat.le_refl len)

/-! ## Non-interference predicate `IsCT` and compositional laws -/

/-- **Constant-time non-interference (shallow trace model).** The explicitly emitted leakage
trace of `f pub sec` depends solely on `pub`. This does **not** constrain pure Lean/Gallina
expressions inside the returned value (see `isCT_pure_accepts_secret_branch`). -/
def IsCT {Pub Sec α : Type} (f : Pub → Sec → CTComp α) : Prop :=
  ∀ (pub : Pub) (sec₁ sec₂ : Sec), (f pub sec₁).2 = (f pub sec₂).2

/-- Extract the canonical public leakage trace of `f` at `pub` using any dummy secret witness. -/
def publicTrace {Pub Sec α : Type} (f : Pub → Sec → CTComp α)
    (defaultSec : Sec) (pub : Pub) : Trace := (f pub defaultSec).2

section IsCTLaws
variable {Pub Sec α β : Type}

/-- Any constant-time computation emits `publicTrace` identically for every secret input. -/
theorem IsCT.trace_eq_publicTrace {f : Pub → Sec → CTComp α}
    (hf : IsCT f) (defaultSec : Sec) (pub : Pub) (sec : Sec) :
    (f pub sec).2 = publicTrace f defaultSec pub := hf pub sec defaultSec
/-- Direct equality of traces for a constant-time computation. -/
theorem IsCT.trace_eq {f : Pub → Sec → CTComp α}
    (hf : IsCT f) (pub : Pub) (sec₁ sec₂ : Sec) :
    (f pub sec₁).2 = (f pub sec₂).2 := hf pub sec₁ sec₂
/-- A computation whose trace equals a public function `t pub` is constant-time. -/
theorem IsCT.of_eq_trace {f : Pub → Sec → CTComp α}
    (t : Pub → Trace) (h : ∀ pub sec, (f pub sec).2 = t pub) : IsCT f :=
  fun pub sec₁ sec₂ => (h pub sec₁).trans (h pub sec₂).symm
/-- Constant-trace characterization of `IsCT`. -/
theorem IsCT.const_trace {f : Pub → Sec → CTComp α}
    (t : Trace) (h : ∀ pub sec, (f pub sec).2 = t) : IsCT f :=
  IsCT.of_eq_trace (fun _ => t) h
/-- Any computation that ignores its secret argument is constant-time. -/
theorem IsCT.const_sec (g : Pub → CTComp α) :
    IsCT (fun (pub : Pub) (_ : Sec) => g pub) := fun _ _ _ => rfl
/-- Pre-composing the secret argument with any function preserves `IsCT`. -/
theorem IsCT.comp_sec {Sec₁ Sec₂ : Type} {f : Pub → Sec₂ → CTComp α}
    (hf : IsCT f) (g : Pub → Sec₁ → Sec₂) :
    IsCT (fun pub sec => f pub (g pub sec)) :=
  fun pub sec₁ sec₂ => hf pub (g pub sec₁) (g pub sec₂)
/-- `CTComp.pure` is trivially `IsCT` in the shallow trace model because it emits `[]`.
**Scope warning (Fable H7):** `IsCT.pure` accepts arbitrary secret-dependent pure Lean/Gallina
conditionals (see `isCT_pure_accepts_secret_branch`). -/
theorem IsCT.pure (a : Pub → Sec → α) :
    IsCT (fun pub sec => CTComp.pure (a pub sec)) := fun _ _ _ => rfl
/-- Emitting a public `LeakEvent` is constant-time. -/
theorem IsCT.emit (e : Pub → LeakEvent) :
    IsCT (fun (pub : Pub) (_ : Sec) => Xiphos.Leakage.emit (e pub)) := fun _ _ _ => rfl
/-- Emitting a public trace is constant-time. -/
theorem IsCT.emitAll (t : Pub → Trace) :
    IsCT (fun (pub : Pub) (_ : Sec) => Xiphos.Leakage.emitAll (t pub)) := fun _ _ _ => rfl

/-- **Sequential composition law.** Binding two constant-time computations preserves `IsCT`. -/
theorem IsCT.bind {f : Pub → Sec → CTComp α} {g : Pub → Sec → α → CTComp β}
    (hf : IsCT f) (hg : ∀ pub sec₁ sec₂ a₁ a₂, (g pub sec₁ a₁).2 = (g pub sec₂ a₂).2) :
    IsCT (fun pub sec => CTComp.bind (f pub sec) (g pub sec)) := fun pub sec₁ sec₂ => by
  simp only [CTComp.bind_snd]; rw [hf pub sec₁ sec₂, hg pub sec₁ sec₂ (f pub sec₁).1 (f pub sec₂).1]

/-- Sequencing (`>>`) two constant-time computations preserves `IsCT`. -/
theorem IsCT.seq {f : Pub → Sec → CTComp α} {g : Pub → Sec → CTComp β}
    (hf : IsCT f) (hg : IsCT g) :
    IsCT (fun pub sec => CTComp.bind (f pub sec) fun _ => g pub sec) :=
  IsCT.bind hf fun pub sec₁ sec₂ _ _ => hg pub sec₁ sec₂

/-- Functorial `map` over any value transformation preserves `IsCT`. -/
theorem IsCT.map {f : Pub → Sec → CTComp α} (hf : IsCT f) (h : Pub → Sec → α → β) :
    IsCT (fun pub sec => h pub sec <$> f pub sec) := fun pub sec₁ sec₂ => by
  simpa only [CTComp.map_snd] using hf pub sec₁ sec₂

/-- Pairing two constant-time computations preserves `IsCT`. -/
theorem IsCT.pair {f : Pub → Sec → CTComp α} {g : Pub → Sec → CTComp β}
    (hf : IsCT f) (hg : IsCT g) :
    IsCT (fun pub sec => CTComp.bind (f pub sec) fun a => CTComp.bind (g pub sec) fun b =>
      CTComp.pure (a, b)) := fun pub sec₁ sec₂ => by
  simp only [CTComp.bind_snd, CTComp.pure_snd, List.append_nil]
  rw [hf pub sec₁ sec₂, hg pub sec₁ sec₂]

/-- `ctSelect` over secret condition and branches is constant-time. -/
theorem IsCT.ctSelect (cond : Pub → Sec → Bool) (whenTrue whenFalse : Pub → Sec → α) :
    IsCT (fun pub sec => Xiphos.Leakage.ctSelect (cond pub sec) (whenTrue pub sec) (whenFalse pub sec)) :=
  fun _ _ _ => rfl

/-- `ctSelectComp` over two constant-time computations is constant-time. -/
theorem IsCT.ctSelectComp (cond : Pub → Sec → Bool) {whenTrue whenFalse : Pub → Sec → CTComp α}
    (ht : IsCT whenTrue) (hf : IsCT whenFalse) :
    IsCT (fun pub sec =>
      Xiphos.Leakage.ctSelectComp (cond pub sec) (whenTrue pub sec) (whenFalse pub sec)) :=
  fun pub sec₁ sec₂ => by simp only [ctSelectComp_snd]; rw [ht pub sec₁ sec₂, hf pub sec₁ sec₂]

/-- **Traceless** `ctEq` over secret values is trivially `IsCT` because it emits `[]`.
Prefer `ctEqBytes` for modeled byte-wise constant-time comparisons. -/
theorem IsCT.ctEq [DecidableEq α] (a b : Pub → Sec → α) :
    IsCT (fun pub sec => Xiphos.Leakage.ctEq (a pub sec) (b pub sec)) := fun _ _ _ => rfl
/-- `ctAndCT` over secret Booleans is constant-time. -/
theorem IsCT.ctAndCT (a b : Pub → Sec → Bool) :
    IsCT (fun pub sec => Xiphos.Leakage.ctAndCT (a pub sec) (b pub sec)) := fun _ _ _ => rfl
/-- `ctEqBytes` over secret fixed-length byte vectors is constant-time. -/
theorem IsCT.ctEqBytes {len : Nat} (a b : Pub → Sec → Vector UInt8 len) :
    IsCT (fun pub sec => Xiphos.Leakage.ctEqBytes (a pub sec) (b pub sec)) :=
  IsCT.of_eq_trace (fun _ => fixedLoopTraceAux len (fun _ => []) len (Nat.le_refl len))
    (fun pub sec => ctEqBytes_snd (a pub sec) (b pub sec))

/-- Branching on a **public** Boolean preserves `IsCT` when both arms are constant-time. -/
theorem IsCT.branchIf_pub (cond : Pub → Bool) {whenTrue whenFalse : Pub → Sec → CTComp α}
    (ht : IsCT whenTrue) (hf : IsCT whenFalse) :
    IsCT (fun pub sec =>
      Xiphos.Leakage.branchIf (cond pub) (whenTrue pub sec) (whenFalse pub sec)) :=
  fun pub sec₁ sec₂ => by
    cases h : cond pub
    · simp only [h, branchIf_false_snd]; exact congrArg _ (hf pub sec₁ sec₂)
    · simp only [h, branchIf_true_snd]; exact congrArg _ (ht pub sec₁ sec₂)

/-- Memory load at a **public** buffer ID and list index is constant-time. -/
theorem IsCT.memLoad_pub (buf : Pub → BufferId) (table : Pub → Sec → List α)
    (idx : Pub → Nat) (default : Pub → Sec → α) :
    IsCT (fun pub sec =>
      Xiphos.Leakage.memLoad (buf pub) (table pub sec) (idx pub) (default pub sec)) :=
  fun _ _ _ => rfl
/-- Memory load at a **public** buffer ID and `Fin n` index is constant-time. -/
theorem IsCT.memLoadFn_pub {n : Nat} (buf : Pub → BufferId) (table : Pub → Sec → Fin n → α)
    (idx : Pub → Fin n) :
    IsCT (fun pub sec => Xiphos.Leakage.memLoadFn (buf pub) (table pub sec) (idx pub)) :=
  fun _ _ _ => rfl

/-- **Fixed-bound loop law.** `fixedLoopAux` is constant-time when each step's trace ignores `sec`
and `acc`. -/
theorem IsCT.fixedLoopAux (n : Nat) (init : Pub → Sec → α)
    (body : Pub → Sec → Fin n → α → CTComp α)
    (hbody : ∀ pub sec₁ sec₂ i acc₁ acc₂,
      (body pub sec₁ i acc₁).2 = (body pub sec₂ i acc₂).2) :
    ∀ (k : Nat) (hk : k ≤ n),
      IsCT (fun pub sec => Xiphos.Leakage.fixedLoopAux n (init pub sec) (body pub sec) k hk)
  | 0, _ => fun _ _ _ => rfl
  | k + 1, hk =>
    IsCT.bind (IsCT.fixedLoopAux n init body hbody k (Nat.le_of_succ_le hk))
      fun pub sec₁ sec₂ acc₁ acc₂ => by
        simp only [CTComp.bind_snd]
        exact congrArg _ (hbody pub sec₁ sec₂ ⟨k, hk⟩ acc₁ acc₂)

/-- **Fixed-bound loop law for `fixedLoop`.** -/
theorem IsCT.fixedLoop (n : Nat) (init : Pub → Sec → α)
    (body : Pub → Sec → Fin n → α → CTComp α)
    (hbody : ∀ pub sec₁ sec₂ i acc₁ acc₂,
      (body pub sec₁ i acc₁).2 = (body pub sec₂ i acc₂).2) :
    IsCT (fun pub sec => Xiphos.Leakage.fixedLoop n (init pub sec) (body pub sec)) :=
  IsCT.fixedLoopAux n init body hbody n (Nat.le_refl n)

/-! ## Negative witness criteria -/

/-- Any pair of secrets yielding distinct leakage traces on the same public input refutes `IsCT`. -/
theorem not_isCT_of_trace_ne {f : Pub → Sec → CTComp α}
    (pub : Pub) (sec₁ sec₂ : Sec) (hne : (f pub sec₁).2 ≠ (f pub sec₂).2) : ¬ IsCT f :=
  fun hct => hne (hct pub sec₁ sec₂)

/-- **Branch-difference negative criterion.** Distinct leading branch bits refute `IsCT`. -/
theorem not_isCT_of_branch_diff {f : Pub → Sec → CTComp α}
    (pub : Pub) (sec₁ sec₂ : Sec) {b₁ b₂ : Bool} {t₁ t₂ : Trace}
    (h₁ : (f pub sec₁).2 = LeakEvent.branch b₁ :: t₁)
    (h₂ : (f pub sec₂).2 = LeakEvent.branch b₂ :: t₂) (hb : b₁ ≠ b₂) : ¬ IsCT f :=
  not_isCT_of_trace_ne pub sec₁ sec₂ fun heq => by
    rw [h₁, h₂] at heq; exact hb (LeakEvent.branch.inj (List.cons.inj heq).1)

/-- An event present in one secret's trace and absent from another's refutes `IsCT`. -/
theorem not_isCT_of_mem_event_diff {f : Pub → Sec → CTComp α}
    (pub : Pub) (sec₁ sec₂ : Sec) {e : LeakEvent}
    (h₁ : e ∈ (f pub sec₁).2) (h₂ : e ∉ (f pub sec₂).2) : ¬ IsCT f :=
  not_isCT_of_trace_ne pub sec₁ sec₂ fun heq => h₂ (heq ▸ h₁)

/-- **Scope-boundary witness (Fable H7).** Because `IsCT` observes only explicitly emitted
`LeakEvent`s in the shallow `CTComp` monad, a secret-dependent pure Lean/Gallina `if` wrapped in
`CTComp.pure` satisfies `IsCT` vacuously. `IsCT` therefore does **not** certify absence of
branching in uninstrumented pure expressions or compiled host code. -/
theorem isCT_pure_accepts_secret_branch :
    IsCT (fun (_ : Unit) (s : Bool) => CTComp.pure (if s then (1 : Nat) else 0)) :=
  IsCT.pure (fun _ s => if s then 1 else 0)

end IsCTLaws

end Xiphos.Leakage
