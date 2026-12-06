import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_26486

def Wp : List ℕ := [0,  1,  3,  4,  5]

def ip (i : ℕ) : ℕ := if i < 0 then i else 0 + (i - 0) % 5

theorem ip_lt (i : ℕ) : ip i < 5 := by
  unfold ip; split <;> omega

theorem ip_succ (i : ℕ) : ip (i + 1) = if ip i + 1 < 5 then ip i + 1 else 0 := by
  unfold ip; split_ifs <;> omega

def Wq : List ℕ := [2,  6,  7,  8]

def iq (i : ℕ) : ℕ := if i < 0 then i else 0 + (i - 0) % 4

theorem iq_lt (i : ℕ) : iq i < 4 := by
  unfold iq; split <;> omega

theorem iq_succ (i : ℕ) : iq (i + 1) = if iq i + 1 < 4 then iq i + 1 else 0 := by
  unfold iq; split_ifs <;> omega

end PEqualNP.Outside.L_lib_26486

open PEqualNP.Outside.L_lib_26486 in
theorem PEqualNP.Outside.L_lib_26486 :
    let N : List (List ℕ) := [[1, 7], [2, 3, 7], [3, 4, 6], [4, 6, 8], [5, 6], [0, 6, 7], [5, 7], [3, 8], [2, 4, 5]]
∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j) := by
  dsimp only
  refine ⟨fun i => Wp.getD (ip i) 0, fun i => Wq.getD (iq i) 0, by decide, by decide, fun i => ⟨?_, ?_⟩, fun i j => ?_⟩
  · dsimp only
    have h := ip_lt i
    rw [ip_succ]
    generalize ip i = k at *
    revert k
    decide
  · dsimp only
    have h := iq_lt i
    rw [iq_succ]
    generalize iq i = k at *
    revert k
    decide
  · dsimp only
    have h1 := ip_lt i
    have h2 := iq_lt j
    generalize ip i = k at *
    generalize iq j = k' at *
    revert k k'
    decide
