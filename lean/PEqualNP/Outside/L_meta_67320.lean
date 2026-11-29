import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_67320 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 19 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 51483280388 (6 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [9, 11]⟩, ⟨.and, [0, 8]⟩, ⟨.and, [1, 10]⟩, ⟨.and, [2, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [3, 16]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [18, 12]⟩, ⟨.and, [4, 19]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [21, 8]⟩, ⟨.or, [22, 12]⟩, ⟨.and, [5, 23]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [25, 15]⟩, ⟨.or, [26, 17]⟩, ⟨.or, [27, 20]⟩, ⟨.or, [28, 24]⟩], 29⟩
  refine ⟨C, ?_, ?_, by decide, by decide⟩
  · simp [C, PEqualNP.MetaComplexity.Monotone2]
  · intro j hj i hi
    have h : j < 18 := hj
    interval_cases j <;> simp [C, PEqualNP.MetaComplexity.NestedCover.gateAt] at hi <;> rcases hi with rfl | rfl <;> decide
