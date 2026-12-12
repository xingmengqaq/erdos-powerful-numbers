import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum

/-! Two witnesses for Question 1 of MathOverflow 508886 (Đào Thanh Oai).
The values at 1 use the convention 1/∞ = 0. This file does not use abc. -/
namespace TwoTriples

/-- The reciprocal of the minimum prime exponent. -/
def weight (n : ℕ) : ℚ :=
  if h : 1 < n then
    1 / (↑(n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr h)
      (fun p => n.factorization p)) : ℚ)
  else 0

def Good (a b c : ℕ) : Prop :=
  0 < a ∧ a < b ∧ a + b = c ∧ Nat.Coprime a b ∧ Nat.Coprime b c ∧
  Nat.Coprime a c ∧ 902576261010649 < c ∧ weight a + weight b + weight c < 1

def Full (k n : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ∣ n → p ^ k ∣ n

lemma weight_bound {k n : ℕ} (hk : 0 < k) (hn : 1 < n) (hf : Full k n) :
    weight n ≤ 1 / (k : ℚ) := by
  have hk' : k ≤ n.primeFactors.inf' (Nat.nonempty_primeFactors.mpr hn)
      (fun p => n.factorization p) := by
    apply Finset.le_inf'
    intro p hp
    obtain ⟨hprime, hdvd, hne⟩ := Nat.mem_primeFactors.mp hp
    exact (hprime.pow_dvd_iff_le_factorization hne).mp (hf p hprime hdvd)
  simp only [weight, hn, ↓reduceDIte]
  exact one_div_le_one_div_of_le (by exact_mod_cast hk) (by exact_mod_cast hk')

lemma full_pow {k n e : ℕ} (_hk : 0 < k) (he : k ≤ e) : Full k (n ^ e) := by
  intro p hp hd
  exact (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) k).trans (pow_dvd_pow n he)

lemma full_mul {k a b : ℕ} (ha : Full k a) (hb : Full k b) : Full k (a*b) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (ha p hp h) b
  · exact dvd_mul_of_dvd_right (hb p hp h) a

lemma total {x y z : ℕ} (hx : 1 < x) (hy : 1 < y) (hz : 1 < z)
    (fx : Full 7 x) (fy : Full 3 y) (fz : Full 2 z) :
    weight x + weight y + weight z < 1 := by
  have ax := weight_bound (by decide : 0 < 7) hx fx
  have ay := weight_bound (by decide : 0 < 3) hy fy
  have az := weight_bound (by decide : 0 < 2) hz fz
  exact lt_of_le_of_lt (add_le_add (add_le_add ax ay) az) (by norm_num)

theorem first :
    Good 58732817814485635123 275926809546939577636 334659627361425212759 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [add_right_comm]
  apply total (by decide) (by decide) (by decide)
  · change Full 7 (667 ^ 7)
    exact full_pow (by decide) (by decide)
  · change Full 3 (11 ^ 4 * 283799 ^ 3)
    exact full_mul (full_pow (by decide) (by decide)) (full_pow (by decide) (by decide))
  · change Full 2 (16611044806 ^ 2)
    exact full_pow (by decide) (by decide)

theorem second :
    Good 11500090442657927734375 78824909408890133729241 90324999851548061463616 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  apply total (by decide) (by decide) (by decide)
  · change Full 7 (5 ^ 9 * 179 ^ 7)
    exact full_mul (full_pow (by decide) (by decide)) (full_pow (by decide) (by decide))
  · change Full 3 (42876681 ^ 3)
    exact full_pow (by decide) (by decide)
  · change Full 2 (300541178296 ^ 2)
    exact full_pow (by decide) (by decide)

theorem question_one : ∃ a b c, Good a b c := ⟨_, _, _, first⟩

#print axioms first
#print axioms second
#print axioms question_one
end TwoTriples
