import PEqualNP.Defs

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_144406 :
    PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18440833009002938346 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨⟨[⟨.or, [0, 3]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [6, 7]⟩], 8⟩, ?_, by decide, ?_⟩
  · intro gt hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl <;> simp
  · decide +kernel
