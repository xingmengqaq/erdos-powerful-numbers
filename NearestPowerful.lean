import GrowingGap
import Mathlib.Data.Nat.Sqrt

/-! The nearest *other* powerful integer. The universal upper bound uses
only the squares. The lower bound uses the effective log-radical estimate. -/

open OAI.NumberTheory.ABC.Effective

namespace Erdos936

def Gap (x d : ℕ) : Prop :=
  0 < d ∧ ∃ y : ℕ, 0 < y ∧ (x+d = y ∨ y+d = x) ∧ Powerful y

lemma square_powerful (s : ℕ) : Powerful (s^2) := by
  intro p hp dv
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow dv) 2

lemma previous_square {x : ℕ} (hx : 4 ≤ x) :
    ∃ d : ℕ, Gap x d ∧ d^2 ≤ 4*x := by
  let s := Nat.sqrt x
  have hs : 2 ≤ s := Nat.le_sqrt'.mpr hx
  have lo : s^2 ≤ x := Nat.sqrt_le' x
  have hi : x < (s+1)^2 := Nat.lt_succ_sqrt' x
  have sq : ∃ t : ℕ, 0 < t ∧ t^2 < x ∧ x ≤ t^2 + 2*s := by
    rcases lo.eq_or_lt with eq | lt
    · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
      rw [ht] at eq ⊢
      refine ⟨t, by omega, ?_, ?_⟩ <;> nlinarith
    · exact ⟨s, by omega, lt, by nlinarith⟩
  obtain ⟨t, ht, lt, close⟩ := sq
  refine ⟨x-t^2, ⟨by omega, t^2, by positivity, .inr (by omega), square_powerful t⟩, ?_⟩
  calc
    (x-t^2)^2 ≤ (2*s)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ 4*x := by rw [mul_pow]; exact Nat.mul_le_mul_left 4 lo

lemma gap_exists {x : ℕ} (hx : 4 ≤ x) : ∃ d, Gap x d := by
  obtain ⟨d, h, _⟩ := previous_square hx
  exact ⟨d, h⟩

open Classical in
noncomputable def nearest (x : ℕ) : ℕ :=
  if hx : 4 ≤ x then Nat.find (gap_exists hx) else 0

/-- Characterize the minimum over both sides of x. -/
lemma nearest_spec {x : ℕ} (hx : 4 ≤ x) :
    Gap x (nearest x) ∧ ∀ d, Gap x d → nearest x ≤ d := by
  classical
  simp only [nearest, hx, ↓reduceDIte]
  exact ⟨Nat.find_spec _, fun _ hd => Nat.find_min' _ hd⟩

theorem nearest_upper {x : ℕ} (hx : 4 ≤ x) : nearest x ^ 2 ≤ 4*x := by
  obtain ⟨d, hd, h⟩ := previous_square hx
  exact (Nat.pow_le_pow_left ((nearest_spec hx).2 d hd) _).trans h

theorem nearest_of_log_radical (abc : LogRadicalBound) {k n x : ℕ}
    (hk : 5 ≤ k) (hn : gapCutoff k ≤ n) (centre : x = 2^n ∨ x = n.factorial) :
    x^(k-4) < nearest x ^ (2*k) ∧ nearest x ^ 2 ≤ 4*x := by
  have kn := (max_le_iff.mp (max_le_iff.mp hn).1).1
  have hx : 4 ≤ x := by
    rcases centre with rfl | rfl
    · exact (by decide : 4 ≤ (2:ℕ)^2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact (by decide : 4 ≤ Nat.factorial 3).trans (Nat.factorial_le (by omega))
  obtain ⟨hd, y, hy, hs, power⟩ := (nearest_spec hx).1
  exact ⟨gap_of_log_radical abc hk hn centre hy hd hs power, nearest_upper hx⟩

open Filter Real
open scoped Topology

/-- Two-sided logarithmic estimates with a common precision and threshold. -/
lemma log_sandwich (abc : LogRadicalBound) {k n x : ℕ}
    (hk : 5 ≤ k) (hn : max (gapCutoff k) (max 131072 (2*k)) ≤ n)
    (centre : x = 2^n ∨ x = n.factorial) :
    (1:ℝ)/2 - 2/k < log (nearest x) / log x ∧
    log (nearest x) / log x ≤ 1/2 + 2/k := by
  obtain ⟨hcut, hn'⟩ := max_le_iff.mp hn
  obtain ⟨hb, h2⟩ := max_le_iff.mp hn'
  have hx : 4^k ≤ x := by
    calc
      4^k = 2^(2*k) := by rw [pow_mul]; rfl
      _ ≤ 2^n := Nat.pow_le_pow_right (by decide) h2
      _ ≤ x := by
        rcases centre with rfl | rfl
        · exact le_rfl
        · exact (Nat.pow_le_pow_left (by decide : 2 ≤ 256) n).trans (factorial_lower hb)
  have hx' : 4 ≤ x :=
    (by decide : 4 ≤ (4:ℕ)^1).trans ((Nat.pow_le_pow_right (by decide) (by omega : 1 ≤ k)).trans hx)
  have hxpos : 0 < x := by omega
  have hp := (nearest_spec hx').1.1
  have hl : 0 < log x := Real.log_pos (by exact_mod_cast (by omega : 1 < x))
  have pk : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  obtain ⟨low, up⟩ := nearest_of_log_radical abc hk hcut centre
  have low' := Real.log_lt_log (by positivity : (0:ℝ) < (x:ℝ)^(k-4))
    (by exact_mod_cast low : (x:ℝ)^(k-4) < (nearest x : ℝ)^(2*k))
  rw [log_pow, log_pow, Nat.cast_sub (by omega : 4 ≤ k), Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_ofNat] at low'
  have up' := Real.log_le_log (by positivity : (0:ℝ) < (nearest x : ℝ)^2)
    (by exact_mod_cast up : (nearest x : ℝ)^2 ≤ 4*x)
  rw [log_pow, log_mul (by norm_num) (by positivity), Nat.cast_ofNat] at up'
  have k4 := Real.log_le_log (by positivity : (0:ℝ) < (4:ℝ)^k)
    (by exact_mod_cast hx : (4:ℝ)^k ≤ x)
  rw [log_pow] at k4
  constructor
  · apply (lt_div_iff₀ hl).mpr
    apply (mul_lt_mul_iff_right₀ pk).mp
    rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ pk.ne']
    linarith only [low']
  · apply (div_le_iff₀ hl).mpr
    apply (mul_le_mul_iff_right₀ pk).mp
    rw [← mul_assoc (k:ℝ) (_ + _), mul_add, mul_div_cancel₀ _ pk.ne']
    linarith only [mul_le_mul_of_nonneg_left up' pk.le, k4, hl]

/-- The same limit holds if the two choices of centre alternate arbitrarily. -/
theorem limit_of_log_radical (abc : LogRadicalBound) (X : ℕ → ℕ)
    (centres : ∀ n, X n = 2^n ∨ X n = n.factorial) :
    Tendsto (fun n => log (nearest (X n)) / log (X n)) atTop (𝓝 (1/2 : ℝ)) := by
  have estimates : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n : ℕ in atTop, 1/2 - ε < log (nearest (X n)) / log (X n) ∧
        log (nearest (X n)) / log (X n) < 1/2 + ε := by
    intro ε pe
    obtain ⟨k, hk⟩ := exists_nat_gt (max 5 (2/ε))
    obtain ⟨h5, hk'⟩ := max_lt_iff.mp hk
    have kp : (0:ℝ) < k := by linarith
    have lt : 2/(k:ℝ) < ε := by
      rw [div_lt_iff₀ kp, mul_comm]
      exact (div_lt_iff₀ pe).mp hk'
    have hkn : 5 ≤ k := by exact_mod_cast h5.le
    filter_upwards [eventually_ge_atTop (max (gapCutoff k) (max 131072 (2*k)))] with n hn
    obtain ⟨a,b⟩ := log_sandwich abc hkn hn (centres n)
    exact ⟨by linarith only [lt, a], by linarith only [lt, b]⟩
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · filter_upwards [estimates _ (sub_pos.mpr ha)] with n hn
    simpa only [sub_sub_cancel] using hn.1
  · filter_upwards [estimates _ (sub_pos.mpr hb)] with n hn
    have t := hn.2
    rw [add_comm (1/2 : ℝ), sub_add_cancel] at t
    exact t

#print axioms limit_of_log_radical
#print axioms nearest_upper
#print axioms nearest_of_log_radical
end Erdos936
