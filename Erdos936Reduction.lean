import OAI.NumberTheory.ABC.Effective.Statement
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-! A common explicit bound for all four variants of Erdős #936.
This module isolates the dependency on the log-radical estimate.
Erdos936.lean supplies the proof of that estimate. -/
open Nat Filter
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

namespace Erdos936

def Powerful (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p^2 ∣ n

def EventuallyNotPowerful (a : ℕ → ℕ) : Prop := ∀ᶠ n in atTop, ¬ Powerful (a n)

noncomputable def N : ℕ := max 131072 (2 * heightThreshold (1/4))

lemma radical_sq {y : ℕ} (pos : 0 < y) (h : Powerful y) : radical y ^ 2 ≤ y := by
  unfold radical
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Nat.prod_primeFactors_pow_factorization pos.ne').ge
  apply Finset.prod_le_prod
  intro p hp
  obtain ⟨pr, dv, nz⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.pow_le_pow_right pr.pos ((pr.pow_dvd_iff_le_factorization nz).mp (h p pr dv))

lemma radical_mul {a b : ℕ} (h : Nat.Coprime a b) :
    radical (a*b) = radical a * radical b := by
  simpa [radical, h.gcd_eq_one] using Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul a b id

lemma rad_pos (n : ℕ) : 0 < radical n := by
  unfold radical
  exact Finset.prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)

/-- The two heights cannot straddle a unit gap. No estimates on prime density enter here. -/
lemma neighbours (abc : LogRadicalBound) {x y : ℕ}
    (hx : 0 < x) (hy : 0 < y) (adj : x + 1 = y ∨ y + 1 = x)
    (large : (heightThreshold (1/4) : ℝ) ≤ Real.log x)
    (small : radical x ^ 4 ≤ x) : ¬ Powerful y := by
  intro power
  have ry := radical_sq hy power
  have hc : Nat.Coprime x y := by
    rcases adj with rfl | rfl <;> simp
  have h : (3/4 : ℝ) * Real.log (max x y : ℕ) < Real.log (radical (x*y)) := by
    have hg := Real.log_le_log (by exact_mod_cast hx : (0:ℝ) < x)
      (by exact_mod_cast le_max_left x y : (x:ℝ) ≤ (max x y : ℕ))
    have hsum : min x y + 1 = max x y := by omega
    have aux := abc (1/4) (by norm_num) (by norm_num) (min x y) 1 (max x y)
      (by omega) (by decide) hsum (by simp) (large.trans hg)
    rw [mul_one, min_mul_max, show (1:ℝ)-1/4 = 3/4 by norm_num] at aux
    exact aux
  have bound : radical (x*y) ^ 4 ≤ (max x y)^3 := by
    rw [radical_mul hc, mul_pow, show radical y ^ 4 = (radical y ^ 2)^2 by rw [← pow_mul]]
    exact (Nat.mul_le_mul (small.trans (le_max_left _ _))
      (Nat.pow_le_pow_left (ry.trans (le_max_right _ _)) 2)).trans_eq
        (by rw [pow_succ (max x y) 2, mul_comm])
  have realBound : (radical (x*y) : ℝ)^4 ≤ ((max x y : ℕ) : ℝ)^3 := by exact_mod_cast bound
  have hlog := Real.log_le_log (pow_pos (by exact_mod_cast rad_pos (x*y) :
    (0:ℝ) < radical (x*y)) 4) realBound
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  rw [Nat.cast_max] at h
  linarith only [h, hlog]

lemma factorial_tail {m n : ℕ} (h : m ≤ n) : m^(n-m) ≤ n.factorial :=
  (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans
    (Nat.factorial_mul_pow_sub_le_factorial h)

lemma factorial_lower {n : ℕ} (hn : 131072 ≤ n) : 256^n ≤ n.factorial := by
  calc
    256^n ≤ 256^(2*(n-65536)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 65536^(n-65536) := by rw [pow_mul]; rfl
    _ ≤ n.factorial := factorial_tail (m:=65536) (by omega)

lemma radical_factorial (n : ℕ) : radical n.factorial = primorial n := by
  unfold radical primorial
  apply Finset.prod_congr _ (by intros; rfl)
  ext p
  rw [Nat.mem_primeFactors, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨pr,dv,_⟩
    exact ⟨Nat.lt_succ_of_le (pr.dvd_factorial.mp dv), pr⟩
  · rintro ⟨lt,pr⟩
    exact ⟨pr, pr.dvd_factorial.mpr (Nat.le_of_lt_succ lt), (Nat.factorial_pos n).ne'⟩

lemma factorial_small {n : ℕ} (hn : 131072 ≤ n) : radical n.factorial ^ 4 ≤ n.factorial := by
  rw [radical_factorial]
  calc
    (primorial n)^4 ≤ (4^n)^4 := Nat.pow_le_pow_left (primorial_le_four_pow n) 4
    _ = 256^n := by rw [← pow_mul, mul_comm n, pow_mul]; rfl
    _ ≤ n.factorial := factorial_lower hn

lemma two_small {n : ℕ} (hn : 131072 ≤ n) : radical (2^n) ^ 4 ≤ 2^n := by
  simp only [radical, Nat.primeFactors_pow 2 (show n ≠ 0 by omega),
    Nat.prime_two.primeFactors, Finset.prod_singleton, id_eq]
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Both neighbours, for any sufficiently large centre with a small radical. -/
lemma both (abc : LogRadicalBound) {n x : ℕ} (hn : N ≤ n)
    (hx : 2^n ≤ x) (hr : radical x ^ 4 ≤ x) :
    ¬ Powerful (x+1) ∧ ¬ Powerful (x-1) := by
  obtain ⟨lo, hi⟩ := max_le_iff.mp hn
  have hx2 : 2 ≤ x := by
    calc
      2 = 2^(1:ℕ) := by decide
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ x := hx
  have hl : (heightThreshold (1/4) : ℝ) ≤ Real.log x := by
    have hreal : (2:ℝ) * heightThreshold (1/4) ≤ n := by exact_mod_cast hi
    have hbase : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hpow : (2:ℝ)^n ≤ x := by exact_mod_cast hx
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    linarith [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) n)]
  exact ⟨neighbours abc (by omega : 0 < x) (by omega : 0 < x+1) (.inl rfl) hl hr,
    neighbours abc (by omega : 0 < x) (by omega : 0 < x-1) (.inr (by omega)) hl hr⟩

theorem uniform_of_log_radical (abc : LogRadicalBound) {n : ℕ} (hn : N ≤ n) :
    (¬ Powerful (2^n+1) ∧ ¬ Powerful (2^n-1)) ∧
    (¬ Powerful (n.factorial+1) ∧ ¬ Powerful (n.factorial-1)) := by
  have hn' := (max_le_iff.mp hn).1
  exact ⟨both abc hn le_rfl (two_small hn'),
    both abc hn ((Nat.pow_le_pow_left (by decide : 2 ≤ 256) n).trans
      (factorial_lower hn')) (factorial_small hn')⟩

#print axioms uniform_of_log_radical
end Erdos936
