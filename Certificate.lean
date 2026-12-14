import Statement
import GasketNondegeneracy

/-!
The expression on the right must have the type specified in Statement.lean.
Lean checks this with no intervening assumptions or argument conversions.
-/

theorem gasket_certificate : GasketConjecture :=
  Gasket.neighbor_sum_nondegeneracy

/-- info: 'gasket_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gasket_certificate

#print axioms gasket_certificate
/-- info: 'Gasket.cell_mean_v29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gasket.cell_mean_v29

#print axioms Gasket.extension_bijective
#print axioms Gasket.eigenvalue_pos
#print axioms Gasket.determinant_pos
#print axioms Gasket.word_constant
