import Poc.Amm

open Poc.Amm

/-- One reserve side. If minting `m` shares required at most `m ≤ a * sh / r`
    (the min-proportional rule), then immediately burning those `m` shares
    pays back at most `a` of that token: `m * (r + a) / (sh + m) ≤ a`. -/
private theorem side_le (r a sh m : Nat) (hm : m ≤ a * sh / r) :
    m * (r + a) / (sh + m) ≤ a := by
  apply Nat.div_le_of_le_mul
  cases r with
  | zero =>
    have hm0 : m = 0 := Nat.le_zero.mp (by simpa using hm)
    rw [hm0]
    simp
  | succ r =>
    have hmul : m * (r + 1) ≤ a * sh := (Nat.le_div_iff_mul_le (Nat.succ_pos r)).mp hm
    rw [Nat.mul_add, Nat.add_mul, Nat.mul_comm sh a]
    exact Nat.add_le_add hmul (Nat.le_refl _)

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  by_cases h : p.shares = 0
  · obtain ⟨h0, h1⟩ := hempty h
    have key : ∀ a, Nat.sqrt (a0 * a1) * a / Nat.sqrt (a0 * a1) ≤ a := by
      intro a
      rcases Nat.eq_zero_or_pos (Nat.sqrt (a0 * a1)) with hz | hp
      · simp [hz]
      · exact Nat.le_of_eq (Nat.mul_div_cancel_left a hp)
    simpa [addLiq, removeLiq, h, h0, h1, Nat.min_self] using ⟨key a0, key a1⟩
  · have hm0 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a0 * p.shares / p.r0 :=
      Nat.min_le_left _ _
    have hm1 : min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) ≤ a1 * p.shares / p.r1 :=
      Nat.min_le_right _ _
    have hk0 := side_le p.r0 a0 p.shares _ hm0
    have hk1 := side_le p.r1 a1 p.shares _ hm1
    simpa [addLiq, removeLiq, h, Nat.min_eq_left (Nat.le_add_left p.shares _)] using ⟨hk0, hk1⟩
