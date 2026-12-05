import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_152525 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1035087118577 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨⟨[⟨.or, [0, 1]⟩, ⟨.or, [3, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [7]⟩, ⟨.and, [9, 10]⟩], 11⟩, ?_, by decide, ?_⟩
  · intro gt hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  · decide +kernel
