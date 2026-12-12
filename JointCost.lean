import TripleBase
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.JointRadical
import OAI.NumberTheory.Transcendence.Arith.Gauge.NFLaws
import OAI.NumberTheory.Transcendence.Arith.Place.Value

/-! The contact cost of two rational points on the thrice-punctured line.
Primes of the common denominator are charged only once. -/
open OAI.NumberTheory.ABC Erdos936 Real
open OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian (step)
open NumberField

namespace Erdos364

def pts (x a b : ℕ) (i : Bool) : ℚ := -((if i then a else b : ℕ) : ℚ) / x

lemma pts_neg {x a b : ℕ} (H : Triple x a b) (i : Bool) : pts x a b i < 0 := by
  have hx := H.hx
  have ha := H.ha
  have hb := ha.trans H.hab
  cases i <;> simp only [pts, Bool.false_eq_true, ↓reduceIte] <;>
    exact div_neg_of_neg_of_pos (by simp; positivity) (by positivity)

private lemma p_rad {p n : ℕ} (hp : Nat.Prime p) (hn : 0 < n) (h : p ∣ n) :
    p ∣ radical n :=
  Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hp,h,hn.ne'⟩)

private lemma unit_nat (v : FinPlace ℚ) {n : ℕ} (h : ¬ v.resPrime.val ∣ n) :
    v.abv (n : ℚ) = 1 := by
  simpa using (v.abv_eq_one_iff (n : 𝓞 ℚ)).mpr (mt (v.natCast_mem n).mp h)

private lemma unit_ratio (v : FinPlace ℚ) {x a : ℕ} (hx : 0 < x)
    (ux : v.abv (x : ℚ) = 1) (ua : v.abv (a : ℚ) = 1) (uy : v.abv (↑(x+a) : ℚ) = 1) :
    v.abv (-(a : ℚ)/x) = 1 ∧ v.abv (1 - -(a : ℚ)/x) = 1 := by
  have h : 1 - -(a : ℚ)/x = (↑(x+a):ℚ)/x := by
    push_cast
    field_simp
    ring
  rw [h, map_div₀, map_div₀, AbsoluteValue.map_neg, ux, ua, uy, div_one]
  exact ⟨rfl,rfl⟩

private lemma fin_cost (v : FinPlace ℚ) {D : ℕ} (hd : 0 < D)
    (h : v.resPrime.val ∣ D) :
    step (.fin v) ≤ 0 - log (v.abv (D : ℚ)) := by
  let p := v.resPrime.val
  have pp := v.resPrime.property
  have he : (1:ℝ) ≤ v.e := by exact_mod_cast v.e_pos
  have lp : 0 ≤ log (p:ℝ) := log_natCast_nonneg p
  have bound : v.abv (D : ℚ) ≤ (p:ℝ)⁻¹ := by
    obtain ⟨k,rfl⟩ := h
    rw [Nat.cast_mul, map_mul, v.abv_resPrime]
    have uk : v.abv (k : ℚ) ≤ 1 := by simpa using v.abv_le_one (k : 𝓞 ℚ)
    exact mul_le_of_le_one_right (by positivity) uk
  have ll := log_le_log (v.abv.pos (by exact_mod_cast hd.ne' : (D:ℚ) ≠ 0)) bound
  rw [log_inv] at ll
  change log (p:ℝ) / v.e ≤ _
  exact (div_le_self lp he).trans (by linarith only [ll])

/-- A product formula applied to a single integer gives the required
upper bound for the mean cost, without choosing representatives of places. -/
theorem joint_cost {x a b : ℕ} (H : Triple x a b) :
    Gauge.mean (jointRad (pts x a b)) ≤
    log a + log b + log (radical x) + log (radical (x+a)) + log (radical (x+b)) := by
  have hx := H.hx
  have ha := H.ha
  have hb := ha.trans H.hab
  have rx := rad_pos x
  have ry := rad_pos (x+a)
  have rz := rad_pos (x+b)
  let D := a * b * radical x * radical (x+a) * radical (x+b)
  have hd : 0 < D := by unfold D; positivity
  have he : log (D:ℝ) - 0 =
      log a + log b + log (radical x) + log (radical (x+a)) + log (radical (x+b)) := by
    unfold D
    simp only [sub_zero, Nat.cast_mul]
    repeat rw [log_mul (by positivity) (by positivity)]
  rw [← he]
  have l := light_jointRad (fun i => (pts_neg H i).ne)
    (fun i => (lt_trans (pts_neg H i) zero_lt_one).ne)
  apply l.hasMean.le ((Gauge.hasMean_arch (P:=Place ℚ) (log (D:ℝ))).sub
    (Gauge.hasMean_log (P:=Place ℚ) (D:ℚ)))
  rintro (v | v)
  all_goals simp only [Gauge.arch, Gauge.isArch_place, Gauge.abv_place,
    Place.abv_fin, Place.abv_inf, Place.not_isInf_fin, Place.isInf_inf, ↓reduceIte]
  case inf =>
    have h : v.val (D:ℚ) = D := NumberField.InfinitePlace.map_natCast v D
    rw [h,sub_self]
    unfold jointRad
    split <;> exact le_rfl
  case fin =>
    by_cases div : v.resPrime.val ∣ D
    · have m := fin_cost v hd div
      unfold jointRad
      split
      · refine le_trans ?_ m
        exact div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
      · exact m
    · have off : ∀ i, (Place.fin v).abv (pts x a b i) = 1 ∧
          (Place.fin v).abv (1 - pts x a b i) = 1 := by
        simp only [D, v.resPrime.property.dvd_mul, not_or] at div
        obtain ⟨⟨⟨⟨da,db⟩,dx⟩,dy⟩,dz⟩ := div
        have ux := unit_nat v (mt (p_rad v.resPrime.property hx) dx)
        rintro (_|_)
        · exact unit_ratio v hx ux (unit_nat v db)
            (unit_nat v (mt (p_rad v.resPrime.property (by positivity)) dz))
        · exact unit_ratio v hx ux (unit_nat v da)
            (unit_nat v (mt (p_rad v.resPrime.property (by positivity)) dy))
      rw [jointRad,ite_eq_left off,unit_nat v div,log_one,sub_zero]

#print axioms joint_cost
end Erdos364
