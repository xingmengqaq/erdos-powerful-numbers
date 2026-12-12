import GrowingGap
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Nth
import Mathlib.Tactic.Ring

/-! Auxiliary inequalities for three powerful numbers at variable distances. -/
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open Erdos936 Real

namespace Erdos364

structure Triple (x a b : ℕ) : Prop where
  hx : 0 < x
  ha : 0 < a
  hab : a < b
  px : Powerful x
  py : Powerful (x+a)
  pz : Powerful (x+b)

/-- The constant must be independent of the three integers. -/
def Controlled (S : ℕ → ℕ → ℕ → Prop) : Prop :=
  ∃ C : ℝ, ∀ x a b : ℕ, Triple x a b → S x a b → log x ≤ C * (1 + log b)

lemma Controlled.or {S T : ℕ → ℕ → ℕ → Prop} (h : Controlled S) (k : Controlled T) :
    Controlled (fun x a b => S x a b ∨ T x a b) := by
  obtain ⟨C,hC⟩ := h
  obtain ⟨D,hD⟩ := k
  refine ⟨max C D, fun x a b H hs => ?_⟩
  have hp : 0 ≤ 1 + log b := by linarith [log_natCast_nonneg b]
  rcases hs with hs | hs
  · exact (hC x a b H hs).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
  · exact (hD x a b H hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)

lemma Controlled.mono {S T : ℕ → ℕ → ℕ → Prop} (h : Controlled S)
    (k : ∀ x a b, Triple x a b → T x a b → S x a b) : Controlled T := by
  obtain ⟨C,hC⟩ := h
  exact ⟨C,fun x a b H ht => hC x a b H (k x a b H ht)⟩

lemma lg {x y : ℕ} (hx : 0 < x) (h : x ≤ y) : log x ≤ log y :=
  log_le_log (by exact_mod_cast hx) (by exact_mod_cast h)

lemma log_r {x : ℕ} (hx : 0 < x) (h : Powerful x) :
    2 * log (radical x) ≤ log x := by
  have u := lg (pow_pos (rad_pos x) 2) (radical_sq hx h)
  rw [Nat.cast_pow, log_pow] at u
  norm_num at u
  exact u

lemma sum_log_r {x a b : ℕ} (h : Triple x a b) (small : b ≤ x) :
    log (radical x) + log (radical (x+a)) + log (radical (x+b))
      ≤ (3/2) * log x + log 2 := by
  have hx := h.hx
  have hab := h.hab
  have hm := lg (show 0 < x+a by omega) (show x+a ≤ 2*x by omega)
  have hn := lg (show 0 < x+b by omega) (show x+b ≤ 2*x by omega)
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by positivity)] at hm hn
  linarith only [hm,hn,log_r hx h.px,log_r (by omega) h.py,log_r (by omega) h.pz]

lemma log_r_mul {x y : ℕ} :
    log (radical (x*y)) ≤ log (radical x) + log (radical y) := by
  have eq : radical (x.gcd y) * radical (x*y) = radical x * radical y :=
    Nat.prod_primeFactors_gcd_mul_prod_primeFactors_mul x y id
  have aux := lg (rad_pos (x*y)) ((Nat.le_mul_of_pos_left _ (rad_pos (x.gcd y))).trans_eq eq)
  rw [Nat.cast_mul, log_mul (by exact_mod_cast (rad_pos x).ne')
    (by exact_mod_cast (rad_pos y).ne')] at aux
  exact aux

lemma log_r_pow (x : ℕ) {n : ℕ} (hn : 0 < n) :
    log (radical (x^n)) = log (radical x) := by
  simp only [radical, Nat.primeFactors_pow x hn.ne']

lemma global_abc (abc : LogRadicalBound) {η : ℝ} (hp : 0 < η) (hs : η < 1/2)
    {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hne : u ≠ v) :
    (1-η)*log (max u v : ℕ) ≤ log (radical u) + log (radical v) +
      log (↑(max u v - min u v : ℕ) : ℝ) + heightThreshold η := by
  have hm : 0 < min u v := by omega
  have hd : 0 < max u v - min u v := by omega
  have he : log (radical (min u v)) + log (radical (max u v)) =
      log (radical u) + log (radical v) := by
    rcases le_total u v with h|h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, add_comm]
  by_cases big : (heightThreshold η : ℝ) ≤ log (max u v : ℕ) - log (↑(max u v - min u v : ℕ) : ℝ)
  · have q := three_terms abc hp hs hm hd (by omega : min u v + (max u v - min u v) = max u v) big
    linarith only [q, he, Nat.cast_nonneg (α := ℝ) (heightThreshold η)]
  · linarith only [big, log_natCast_nonneg (radical u), log_natCast_nonneg (radical v),
      mul_nonneg hp.le (log_natCast_nonneg (max u v))]

/-- A first-order expansion with a quadratic remainder, multiplied by x²
so the same formula works for exponents zero and one. -/
lemma expansion (x u : ℝ) (hx : 0 ≤ x) (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ (x+u)^n * x^2 - x^(n+2) - n*u*x^(n+1) ∧
    (x+u)^n * x^2 - x^(n+2) - n*u*x^(n+1) ≤ (n:ℝ)^2 * u^2 * (x+u)^n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have fact : (x+u)^(n+1) * x^2 - x^(n+1+2) - (↑(n+1:ℕ):ℝ)*u*x^(n+1+1) =
        ((x+u)^n*x^2 - x^(n+2) - n*u*x^(n+1)) * (x+u) + n*u^2*x^(n+1) := by
      push_cast
      simp only [pow_succ]
      ring
    rw [fact]
    refine ⟨add_nonneg (mul_nonneg ih.1 (by positivity)) (by positivity), ?_⟩
    calc
      _ ≤ (n:ℝ)^2 * u^2 * (x+u)^n * (x+u) + n*u^2*(x+u)^(n+1) :=
        add_le_add (mul_le_mul_of_nonneg_right ih.2 (by positivity))
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hx (le_add_of_nonneg_right hu) _) (by positivity))
      _ ≤ _ := by
        push_cast
        rw [pow_succ (x+u) n]
        have hh : 0 ≤ ((n:ℝ)+1)*u^2*(x+u)^n*(x+u) := by positivity
        linarith only [hh]

end Erdos364
