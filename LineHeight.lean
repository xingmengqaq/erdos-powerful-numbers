import Slopes
import JointCost
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Roots
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int

/-! On every nonexceptional line the height of a root is controlled by
the height of the slope. -/
open OAI.NumberTheory.Transcendence.Arith Real
open Polynomial

namespace Erdos364

lemma height_nat {x : ℕ} (hx : 0 < x) : height (x : ℚ) = log (x:ℝ) := by
  have h : (1:ℝ) ≤ x := by exact_mod_cast hx
  simpa [max_eq_right h] using height_intCast ℚ (x:ℤ)

lemma height_frac {x a : ℕ} (hx : 0 < x) (ha : 0 < a) :
    log x ≤ log a + height (-(a:ℚ)/x) := by
  have e : -(a:ℚ) / (-(a:ℚ) / x) = x := by field_simp
  have q := height_div_le (-(a:ℚ)) (-(a:ℚ)/x)
  rwa [e,height_neg,height_nat hx,height_nat ha] at q

private lemma coeff_add (p q : ℚ[X]) :
    affineHeight (p+q).coeff ≤ log 2 + (affineHeight p.coeff + affineHeight q.coeff) := by
  have he : (p+q).coeff = fun i => p.coeff i + q.coeff i := by
    funext i; rw [Polynomial.coeff_add]
  rw [he]
  exact affineHeight_add_le p.finite_range_coeff q.finite_range_coeff

private lemma coeff_linear (p : ℚ[X]) (s : ℚ) :
    affineHeight (p * (C s * X)).coeff ≤
    log 2 + (affineHeight p.coeff + height s) := by
  have hm := affineHeight_mul_le p.finite_range_coeff
    (Set.finite_range_const (α:=ℕ) (c:=s))
  have hh := affineHeight_coeff_mul_X_sub_C_le (p*C s) 0
  rw [map_zero,sub_zero,height_zero,add_zero,mul_assoc] at hh
  have he : (p*C s).coeff = fun i => p.coeff i * s := by
    funext i; rw [coeff_mul_C]
  rw [he] at hh
  exact hh.trans (by
    apply add_le_add le_rfl
    exact hm.trans (add_le_add le_rfl (affineHeight_const_le s)))

theorem line_height (P : Plane) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ r : ℚ, affineHeight (line P r).coeff ≤ K * (1 + height r) := by
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C c =>
    refine ⟨affineHeight (C c : ℚ[X]).coeff, affineHeight_nonneg _, fun r => ?_⟩
    simp only [line,MvPolynomial.aeval_C,Polynomial.algebraMap_eq]
    exact le_mul_of_one_le_right (affineHeight_nonneg _) (le_add_of_nonneg_right (height_nonneg r))
  | add p q hp hq =>
    obtain ⟨A,hA,pa⟩ := hp
    obtain ⟨B,hB,pb⟩ := hq
    refine ⟨log 2 + A+B,by positivity, fun r => ?_⟩
    have e : line (p+q) r = line p r + line q r := map_add _ p q
    rw [e]
    exact (coeff_add _ _).trans (by
      linarith only [pa r, pb r, mul_nonneg l2 (height_nonneg r)])
  | mul_X p i hp =>
    obtain ⟨A,hA,pa⟩ := hp
    refine ⟨log 2 + A+1,by positivity, fun r => ?_⟩
    let s : ℚ := if i then r else 1
    have hs : height s ≤ height r := by
      unfold s
      split
      · exact le_rfl
      · rw [height_one]; exact height_nonneg r
    have e : line (p * MvPolynomial.X i) r = line p r * (C s * X) := by
      rw [line,map_mul,MvPolynomial.aeval_X];rfl
    rw [e]
    exact (coeff_linear _ _).trans (by
      linarith only [pa r, hs, mul_nonneg l2 (height_nonneg r)])

lemma root_case (P : Plane) :
    Controlled (fun x a b => MvPolynomial.aeval (pts x a b) P = 0 ∧ line P ((a:ℚ)/b) ≠ 0) := by
  obtain ⟨K,hK,h⟩ := line_height P
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨log 2 + 2*K + 1, fun x a b H e => ?_⟩
  have hx := H.hx
  have ha := H.ha
  have hb := ha.trans H.hab
  have root : (line P ((a:ℚ)/b)).IsRoot (-(b:ℚ)/x) := by
    rw [Polynomial.IsRoot,line_eval]
    have f : (fun i : Bool => if i then ((a:ℚ)/b) * (-(b:ℚ)/x) else -(b:ℚ)/x) =
        pts x a b := by
      funext i
      cases i
      · rfl
      · change (a:ℚ)/b * (-(b:ℚ)/x) = -(a:ℚ)/x
        field_simp
    rw [f,e.1]
  have bound := height_root_le e.2 root
  have ratio := height_div_le (a:ℚ) (b:ℚ)
  rw [height_nat ha, height_nat hb] at ratio
  have small := mul_le_mul_of_nonneg_left
    (ratio.trans (add_le_add (lg ha H.hab.le) le_rfl)) hK
  linarith only [height_frac hx hb,bound,
    projectiveHeight_le_affineHeight (line P ((a:ℚ)/b)).coeff, h ((a:ℚ)/b),small,
    hK,mul_nonneg l2 (log_natCast_nonneg b)]

#print axioms root_case
end Erdos364
