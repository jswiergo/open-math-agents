import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R3

/-! Every `p ∈ S` is an odd prime (it does not divide `2 ^ a * c` with `a ≥ 5`), so `2 ∣ 1 + p` and
`2 ^ |S|` divides the left side. The right side is `2 ^ (a + 1) * (c * ∏ p)` with `c * ∏ p` odd,
so `2 ^ |S| ∣ 2 ^ (a + 1)`, i.e. `|S| ≤ a + 1`. -/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H2_R2_H1_R3.H1 := by
  intro c a S hc ha hS h
  have hodd : ∀ p ∈ S, Odd p := fun p hp => (hS p hp).1.odd_of_ne_two (by
    rintro rfl
    exact (hS 2 hp).2 (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) c))
  have hd : 2 ^ S.card ∣ ∏ p ∈ S, (1 + p) := by
    rw [← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => by
      obtain ⟨k, hk⟩ := hodd p hp
      exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime (2 ^ S.card) (c * ∏ p ∈ S, p) :=
    Nat.Coprime.pow_left _ (Nat.Coprime.mul_right (Nat.coprime_two_left.2 hc)
      (Nat.Coprime.prod_right fun p hp => Nat.coprime_two_left.2 (hodd p hp)))
  have hdiv : 2 ^ S.card ∣ 2 ^ (a + 1) * (c * ∏ p ∈ S, p) := by
    have := hd.trans (Dvd.intro_left _ h)
    rwa [show 2 * (2 ^ a * c) * ∏ p ∈ S, p = 2 ^ (a + 1) * (c * ∏ p ∈ S, p) by ring] at this
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).1 (hcop.dvd_of_dvd_mul_right hdiv)
