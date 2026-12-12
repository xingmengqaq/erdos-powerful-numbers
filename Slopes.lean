import FixedSlope
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots

/-! Reduce the identically zero specializations of a nonzero exceptional
polynomial to finitely many fixed slopes. -/
open OAI.NumberTheory.ABC.Effective
open Polynomial

namespace Erdos364
noncomputable section

abbrev Plane := MvPolynomial Bool ℚ

def line (P : Plane) (r : ℚ) : ℚ[X] :=
  MvPolynomial.aeval (fun i : Bool => C (if i then r else 1) * X) P

def slice (P : Plane) (t : ℚ) : ℚ[X] :=
  MvPolynomial.aeval (fun i : Bool => if i then X * C t else C t) P

lemma line_eval (P : Plane) (r t : ℚ) :
    (line P r).eval t = MvPolynomial.aeval
      (fun i : Bool => if i then r*t else t) P := by
  unfold line
  induction P using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    cases i <;> simp only [Bool.false_eq_true,↓reduceIte,eval_C,eval_mul,eval_X,one_mul]

lemma slice_eval (P : Plane) (r t : ℚ) :
    (slice P t).eval r = (line P r).eval t := by
  rw [line_eval]
  unfold slice
  induction P using MvPolynomial.induction_on with
  | C c => simp [Polynomial.algebraMap_eq]
  | add p q hp hq => simp only [map_add, eval_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul,eval_mul,hp,map_mul,MvPolynomial.aeval_X,MvPolynomial.aeval_X]
    cases i <;> simp only [Bool.false_eq_true,↓reduceIte,eval_C,eval_mul,eval_X]

lemma slope_finite {P : Plane} (hp : P ≠ 0) : {r : ℚ | line P r = 0}.Finite := by
  classical
  have ex : ∃ t, slice P t ≠ 0 := by
    by_contra! h
    apply (mul_ne_zero hp (MvPolynomial.X_ne_zero (R:=ℚ) false))
    apply MvPolynomial.funext
    intro z
    rw [map_mul,MvPolynomial.eval_X,map_zero]
    by_cases hz : z false = 0
    · exact mul_eq_zero_of_right _ hz
    have hv := slice_eval P (z true / z false) (z false)
    rw [h,eval_zero,line_eval,div_mul_cancel₀ _ hz] at hv
    have e : (fun i : Bool => if i then z true else z false) = z := by
      funext i; cases i <;> rfl
    rw [e] at hv
    have he : MvPolynomial.eval z P = 0 := hv.symm
    rw [he,zero_mul]
  obtain ⟨t,ht⟩ := ex
  refine (slice P t).roots.toFinset.finite_toSet.subset ?_
  intro r hr
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots ht, Polynomial.IsRoot,
    slice_eval, (show line P r = 0 from hr), eval_zero]

lemma one_slope (abc : LogRadicalBound) (r : ℚ) :
    Controlled (fun _ a b => (a:ℚ)/b = r) := by
  by_cases exists_pair : ∃ m n : ℕ, 0 < m ∧ m < n ∧ (m:ℚ)/n = r
  · obtain ⟨m,n,hm,hlt,rfl⟩ := exists_pair
    refine (fixed abc n m hm hlt).mono ?_
    intro x a b h eq
    have hb := h.ha.trans h.hab
    have hn := hm.trans hlt
    have he := (div_eq_div_iff (by positivity : (b:ℚ) ≠ 0)
      (by positivity : (n:ℚ) ≠ 0)).mp eq
    rw [mul_comm (a:ℚ)] at he
    exact_mod_cast he
  exact ⟨0, fun x a b h eq => (exists_pair ⟨a,b,h.ha,h.hab,eq⟩).elim⟩

lemma finite_slopes (abc : LogRadicalBound) {s : Set ℚ} (hs : s.Finite) :
    Controlled (fun _ a b => (a:ℚ)/b ∈ s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨0,fun _ _ _ _ h => h.elim⟩
  | @insert r s hr hs ih => exact (one_slope abc r).or ih

#print axioms slope_finite
#print axioms finite_slopes
end
end Erdos364
