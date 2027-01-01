module
-- Module-system port for Palomar. Original source credits are in NOTICE.

import Lean
import all Conjectures.PaperProblems.LandauCommonZeroRigidity
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDConstraints.Tradeoff
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDGerm.LDGerm
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDGrowth.GluedBranches
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDImplicit.Implicit
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDLine.LDLine
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDPoly.Poly
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Dichotomy
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.MonicLimit
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Reflection
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDReflect.Unbounded
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDRegular.Regular
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LDShape.Shape
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Circle
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Collapse
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Common
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Jet
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Rigidity
import all Conjectures.PaperProblems.LandauCommonZeroRigidity.LandauLimit.Scaling
import all Paper.Bound
import all Paper.Modes
import all Paper.Restriction
import all Paper.States

/-!
Run with `lake env lean Audit.lean` after `lake build`.
Inspect the transitive axiom dependencies of all theorem declarations
(including private and generated ones) in the two local libraries.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let mut decls : Array Name := #[]
  let mut mods : NameSet := {}
  for (n, ci) in env.constants do
    unless ci.isTheorem do continue
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`Conjectures.PaperProblems.LandauCommonZeroRigidity).isPrefixOf m ||
        (`Paper).isPrefixOf m do continue
    mods := mods.insert m
    decls := decls.push n
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut found : NameSet := {}
  for n in decls do
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
      found := found.insert ax
  unless mods.toList.length == 23 do throwError "Unexpected module count: {mods.toList}"
  logInfo m!"Checked {decls.size} theorems in {mods.toList.length} modules. Axioms: {found.toList}"

#print axioms Conjectures.PaperProblems.LandauCommonZeroRigidity
#print axioms LandauJets.dimension_bound
#print axioms LandauModes.criterion
#print axioms LandauRestriction.common_zeros
#print axioms LandauRestriction.dimension
#print axioms LandauRestriction.circles
