import Erdos1208DistinctDistances

/-! Checks that `Erdos1208DistinctDistances.proof` proves `Erdos1208DistinctDistances.statement`
and prints the axioms the proof depends on. -/

theorem check : Erdos1208DistinctDistances.statement := Erdos1208DistinctDistances.proof

#print axioms check
