import OMAStatements.S_oeis_a286015
import Mathlib

-- Shorter proof (the first solve keeps its credit).

open OMA.S_oeis_a286015

theorem OMA.solution : type_of% @OMA.S_oeis_a286015.main := by
  intro n _
  refine Finset.sum_congr rfl fun j _ => ?_
  have e (t) : partTotal t (j + 1) = (j + 1) * t + firstRow (j + 1) := by
    simp [partTotal, firstRow, Finset.sum_add_distrib, Nat.mul_comm]
  have : 0 < firstRow (j + 1) := by simp [firstRow, Finset.sum_range_succ]
  unfold entry
  split_ifs with h
  · obtain ⟨u, hu⟩ := h.2
    have : ∀ t, partTotal t (j + 1) = n ↔ t = u := fun t => by
      rw [e]; exact ⟨fun h1 => Nat.eq_of_mul_eq_mul_left (by omega : 0 < j + 1) (by omega), by rintro rfl; omega⟩
    simp_rw [this, Finset.sum_ite_eq', hu, Nat.mul_div_cancel_left _ (by omega : 0 < j + 1)]
    rw [if_pos (Finset.mem_range.2 (by have := Nat.le_mul_of_pos_left u (by omega : 0 < j + 1); omega)), add_comm]
  · exact Finset.sum_eq_zero fun t _ => if_neg fun h' => h ⟨by rw [e] at h'; omega, t, by rw [e] at h'; omega⟩
