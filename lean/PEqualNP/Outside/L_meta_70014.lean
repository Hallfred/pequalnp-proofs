import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_70014 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 9673793 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.not, [1]⟩, ⟨.and, [5, 10]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [1, 12]⟩,
      ⟨.and, [6, 13]⟩, ⟨.and, [7, 12]⟩, ⟨.and, [8, 4]⟩,
      ⟨.or, [11, 14]⟩, ⟨.or, [15, 16]⟩, ⟨.or, [17, 18]⟩], 19⟩
  refine ⟨C, ?_, ?_, by decide, by decide⟩
  · simp [C, PEqualNP.MetaComplexity.FanInTwo]
  · intro j hj i hi
    have h : j < 10 := hj
    interval_cases j <;>
      simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;>
      rcases hi with rfl | rfl <;> decide
