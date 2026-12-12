import Erdos936Reduction
import Mathlib.Tactic.FieldSimp

/-! An effective exclusion interval around the two centres in Erdős #936.
All estimates here take the effective log-radical inequality as an argument. -/

open Real
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective

namespace Erdos936

private lemma lg_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    log a ≤ log b :=
  Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast hab)

private lemma lg_prod {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    log (↑(a * b) : ℝ) = log a + log b := by
  rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]

private lemma rad_dvd_bound {a b : ℕ} (hb : 0 < b) (h : a ∣ b) : radical a ≤ radical b := by
  unfold radical
  exact Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hb.ne')
    (fun i hi _ => (Nat.prime_of_mem_primeFactors hi).one_le)

private lemma rad_le {b : ℕ} (hb : 0 < b) : radical b ≤ b := by
  exact Nat.le_of_dvd hb (Nat.prod_primeFactors_dvd b)

/-- Cancel the gcd before applying abc. The distance pays for the gcd
and the radical of its own remaining quotient, together. -/
lemma three_terms (abc : LogRadicalBound) {η : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    {a d c : ℕ} (ha : 0 < a) (hd : 0 < d) (hs : a + d = c)
    (large : (heightThreshold η : ℝ) ≤ log c - log d) :
    (1-η) * log c < log (radical a) + log d + log (radical c) := by
  obtain ⟨g, u, v, hg, huv, hu, hv⟩ := Nat.exists_coprime' (Nat.gcd_pos_of_pos_left d ha)
  have hc : 0 < c := by omega
  have hu' : 0 < u := Nat.pos_of_mul_pos_right (hu ▸ ha : 0 < u*g)
  have hv' : 0 < v := Nat.pos_of_mul_pos_right (hv ▸ hd : 0 < v*g)
  have hw : 0 < u+v := by omega
  have he : c = (u+v)*g := by rw [← hs, hu, hv, add_mul]
  have lc : log c = log (↑(u+v) : ℝ) + log g := by
    rw [he]; exact lg_prod hw hg
  have ld : log d = log v + log g := by rw [hv]; exact lg_prod hv' hg
  have main := abc η hη hη' u v (u+v) hu' hv' rfl huv (by
    linarith only [large, lc, ld, log_natCast_nonneg v])
  have hcop : Nat.Coprime (u*v) (u+v) := by
    exact Nat.Coprime.mul_left (Nat.coprime_self_add_right.mpr huv)
      (Nat.coprime_add_self_right.mpr huv.symm)
  rw [radical_mul hcop, radical_mul huv, lg_prod (Nat.mul_pos (rad_pos u) (rad_pos v)) (rad_pos _),
    lg_prod (rad_pos _) (rad_pos _)] at main
  have lu := lg_mono (rad_pos _) (rad_dvd_bound ha (show u ∣ a from ⟨g,hu⟩))
  have lw := lg_mono (rad_pos _) (rad_dvd_bound hc (show u+v ∣ c from ⟨g,he⟩))
  have lv := lg_mono (rad_pos _) (rad_le hv')
  rw [lc, ld]
  linarith only [lu, lv, lw, main, mul_nonneg hη.le (log_natCast_nonneg g)]

/-- A gap estimate valid even if the powerful neighbour and the centre
share prime factors, and regardless of which one is larger. -/
theorem distance_estimate (abc : LogRadicalBound) {η : ℝ} (hη : 0 < η) (hη' : η < 1/2)
    {x y d : ℕ} (hx : 0 < x) (hy : 0 < y) (hd : 0 < d)
    (hs : x + d = y ∨ y + d = x) (power : Powerful y)
    (large : 2 * (heightThreshold η : ℝ) ≤ log x) :
    (1/2-η) * log x < log (radical x) + log d := by
  by_contra! tooClose
  have hsmall : log d ≤ log x / 2 := by
    linarith only [tooClose, log_natCast_nonneg (radical x),
      mul_nonneg hη.le (log_natCast_nonneg x)]
  have ly : 2 * log (radical y) ≤ log y := by
    have h := lg_mono (pow_pos (rad_pos _) 2) (radical_sq hy power)
    rw [Nat.cast_pow, Real.log_pow] at h
    norm_num at h
    exact h
  rcases hs with h | h
  · have lxy := lg_mono hx (show x ≤ y by omega)
    have t := three_terms abc hη hη' hx hd h (by linarith only [lxy, large, hsmall])
    linarith only [t, ly, tooClose, mul_le_mul_of_nonneg_left lxy (sub_nonneg.mpr hη'.le)]
  · have lyx := lg_mono hy (show y ≤ x by omega)
    have t := three_terms abc hη hη' hy hd h (by linarith only [large, hsmall])
    linarith only [t, ly, tooClose, lyx]

/-- At any integer precision k ≥ 5, this is a common cutoff for both centres. -/
noncomputable def gapCutoff (k : ℕ) : ℕ :=
  max (max k (2 * 16^k)) (4 * heightThreshold (1 / (k : ℝ)))

private lemma large_log {k n x : ℕ} (hn : gapCutoff k ≤ n) (hx : 2^n ≤ x) :
    2 * (heightThreshold (1 / (k : ℝ)) : ℝ) ≤ log x := by
  have hi := (max_le_iff.mp hn).2
  have hreal : (4:ℝ) * heightThreshold (1 / (k : ℝ)) ≤ n := by exact_mod_cast hi
  have hbase : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hp := lg_mono (by positivity) hx
  rw [Nat.cast_pow, log_pow, Nat.cast_ofNat] at hp
  linarith only [mul_le_mul_of_nonneg_left hbase (Nat.cast_nonneg (α := ℝ) n), hp, hreal]

private lemma factorial_cut {k n : ℕ} (hk : 5 ≤ k) (hn : 2*16^k ≤ n) :
    2^n ≤ n.factorial ∧ radical n.factorial ^ k ≤ n.factorial := by
  have big : (4^k)^n ≤ n.factorial := by
    calc
      (4^k)^n ≤ (4^k)^(2*(n-16^k)) :=
        Nat.pow_le_pow_right (by positivity) (by omega)
      _ = (16^k)^(n-16^k) := by
        rw [pow_mul, ← pow_mul (4:ℕ) k 2, mul_comm k 2, pow_mul (4:ℕ) 2 k]
        rfl
      _ ≤ n.factorial := factorial_tail (m:=16^k) (by omega)
  have h4 : 2 ≤ (4:ℕ)^k := (by decide : 2 ≤ (4:ℕ)^1).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨(Nat.pow_le_pow_left h4 _).trans big, ?_⟩
  rw [radical_factorial]
  calc
    (primorial n)^k ≤ (4^n)^k := Nat.pow_le_pow_left (primorial_le_four_pow n) k
    _ = (4^k)^n := by rw [← pow_mul, mul_comm n, pow_mul]
    _ ≤ n.factorial := big

/-- When X = 2^n or n! and D is the positive distance from X to a
positive powerful integer, D > X^(1/2 - 2/k). Exact integer form. -/
theorem gap_of_log_radical (abc : LogRadicalBound) {k n x y d : ℕ}
    (hk : 5 ≤ k) (hn : gapCutoff k ≤ n) (centre : x = 2^n ∨ x = n.factorial)
    (hy : 0 < y) (hd : 0 < d) (hs : x + d = y ∨ y + d = x) (power : Powerful y) :
    x^(k-4) < d^(2*k) := by
  obtain ⟨hk', hn'⟩ := max_le_iff.mp (max_le_iff.mp hn).1
  have est : 2^n ≤ x ∧ radical x ^ k ≤ x := by
    rcases centre with rfl | rfl
    · refine ⟨le_rfl, ?_⟩
      simp only [radical, Nat.primeFactors_pow 2 (show n ≠ 0 by omega),
        Nat.prime_two.primeFactors, Finset.prod_singleton, id_eq]
      exact Nat.pow_le_pow_right (by decide) hk'
    · exact factorial_cut hk hn'
  have hx : 0 < x := lt_of_lt_of_le (by positivity) est.1
  have hkr : (5:ℝ) ≤ k := by exact_mod_cast hk
  have pk : (0:ℝ) < k := by linarith
  have he : (1:ℝ) / k < 1/2 := by rw [div_lt_iff₀ pk]; linarith
  have main := distance_estimate abc (by positivity) he hx hy hd hs power (large_log hn est.1)
  have small := lg_mono (pow_pos (rad_pos _) k) est.2
  rw [Nat.cast_pow, log_pow] at small
  have scaled := mul_lt_mul_of_pos_left main pk
  rw [← mul_assoc, mul_sub, mul_one_div_cancel pk.ne'] at scaled
  have goal : log ((x:ℝ) ^ (k-4)) < log ((d:ℝ) ^ (2*k)) := by
    rw [log_pow, log_pow, Nat.cast_sub (by omega : 4 ≤ k), Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_ofNat]
    linarith only [small, scaled]
  exact_mod_cast (Real.log_lt_log_iff (by positivity) (by positivity)).mp goal

#print axioms distance_estimate
#print axioms gap_of_log_radical
end Erdos936
