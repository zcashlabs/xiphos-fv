import Xiphos.TrustedDefs
import Lean

/-!
Run `lake env lean scripts/review_inventory.lean` after building the checkout.
Count project abbreviations at the review name and along the type down to the first
non-abbreviation. Do not traverse proofs or charge a mathematical definition as an alias.
Columns give entry hops, deepest chain in the type, explicit propositional premises and
one such chain. Skip generated projections when counting hops and instances when counting premises.
-/

open Lean Meta Elab Command

private def abbreviation? (env : Environment) (n : Name) : Option Expr := do
  guard (n.getRoot == `Xiphos && !env.isProjectionFn n)
  let .defnInfo d ← env.find? n | none
  guard d.hints.isAbbrev
  return d.value

private def hops (env : Environment) (e : Expr) : Nat → List Name
  | 0 => []
  | fuel + 1 => e.getUsedConstants.foldl (init := []) fun high n =>
    match abbreviation? env n with
    | none => high
    | some body =>
      let path := n :: hops env body fuel
      if path.length > high.length then path else high

run_cmd do
  let env ← getEnv
  let aliases := env.constants.toList.filter fun (n, _) =>
    n.getPrefix == `Xiphos.TrustedDefs && (abbreviation? env n).isSome
  logInfo m!"TrustedDefs abbreviations: {aliases.length}"
  for n in [
    `xiphos_unified_rom_ind_cca2_u12_prob_le,
    `xiphos768_unified_rom_capstone_of_dfr, `xiphos1024_unified_rom_capstone_of_dfr,
    `xiphos768_unified_rom_capstone, `xiphos1024_unified_rom_capstone,
    `adaptive_seeded_unlinkability_prob_le, `xiphos_interactive_qrom_seeded_unlinkability_prob_le,
    `xiphos768_qrom_unlinkability_capstone, `xiphos1024_qrom_unlinkability_capstone,
    `kopis768_unified_rom_spread_discharged_242, `kopis1024_unified_rom_spread_discharged_242,
    `honest_implicit_hq_tight_ind_cca2_u12_prob_le,
    `kopis768_implicit_hq_tight_spread_dfr_discharged_prob_le,
    `kopis1024_implicit_hq_tight_spread_dfr_discharged_prob_le] do
    let name := `Xiphos.TrustedDefs ++ n
    let some info := env.find? name | throwError "missing {name}"
    let entry : Nat := if (abbreviation? env name).isSome then 1 else 0
    let path := hops env info.type 32
    let depth := path.length
    if depth == 32 then throwError "increase depth limit for {name}"
    let premises ← liftTermElabM do
      forallTelescope info.type fun xs _ => do
        let props ← xs.filterM fun x => do
          let d ← x.fvarId!.getDecl
          return d.binderInfo.isExplicit && (← isProp d.type)
        return props.size
    logInfo m!"{n} {entry} {depth} {premises} {path}"
