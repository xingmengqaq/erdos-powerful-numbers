import LineHeight

/-! Deduce the uniform three-point spacing inequality from the two
upstream theorems. No exception for bounded x is needed. -/
open OAI.NumberTheory.ABC.Effective
open OAI.NumberTheory.Vojta.Unbounded
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open OAI.NumberTheory.Transcendence.Arith
open Erdos936 Real

namespace Erdos364

lemma off_curve (joint : JointRadicalBound) :
    ∃ P : Plane, P ≠ 0 ∧ Controlled (fun x a b => MvPolynomial.aeval (pts x a b) P ≠ 0) := by
  obtain ⟨P,hP,p⟩ := joint Bool (1/8) (by norm_num)
  obtain ⟨C,hC⟩ := p 1 (by norm_num)
  let D := C * cost 1 ℚ
  have l2 : 0 ≤ log 2 := log_nonneg (by norm_num)
  refine ⟨P,hP,4*(log 2 + |D|)+16, fun x a b H out => ?_⟩
  have hx := H.hx
  have ha := H.ha
  have hb := ha.trans H.hab
  have lb := log_natCast_nonneg b
  have k := mul_nonneg (add_nonneg l2 (abs_nonneg D)) lb
  by_cases small : b ≤ x
  swap
  · linarith only [lg hx (by omega : x ≤ b),k,lb,l2,abs_nonneg D]
  have low := hC ℚ (pts x a b) out (fun i => (pts_neg H i).ne)
    (fun i => (lt_trans (pts_neg H i) zero_lt_one).ne)
  rw [Fintype.sum_bool] at low
  have below : (1-(1:ℝ)/8) * (height (-(a:ℚ)/x) + height (-(b:ℚ)/x)) ≤
      log a + log b + log (OAI.NumberTheory.ABC.radical x) +
      log (OAI.NumberTheory.ABC.radical (x+a)) +
      log (OAI.NumberTheory.ABC.radical (x+b)) + D :=
    low.trans (add_le_add (joint_cost H) le_rfl)
  linarith only [below, height_frac hx ha, height_frac hx hb, lg ha H.hab.le,
    sum_log_r H small, k, le_abs_self D, lb]

theorem all_triples (abc : LogRadicalBound) (joint : JointRadicalBound) :
    Controlled (fun _ _ _ => True) := by
  obtain ⟨P,hP,out⟩ := off_curve joint
  have lines := finite_slopes abc (slope_finite hP)
  refine (out.or ((root_case P).or lines)).mono ?_
  intro x a b _ _
  by_cases eq : MvPolynomial.aeval (pts x a b) P = 0
  · by_cases l : line P ((a:ℚ)/b) = 0
    · exact .inr (.inr l)
    · exact .inr (.inl ⟨eq,l⟩)
  · exact .inl eq

def PowerGap : Prop := ∃ c : ℝ, 0 < c ∧
  ∀ x a b : ℕ, Triple x a b → (x:ℝ)^c < b

theorem powerGap_of_bounds (abc : LogRadicalBound) (joint : JointRadicalBound) : PowerGap := by
  obtain ⟨C,h⟩ := all_triples abc joint
  refine ⟨1/(3*|C|+1), by positivity, fun x a b H => ?_⟩
  have hx := H.hx
  have ha := H.ha
  have hab := H.hab
  have hb := ha.trans hab
  have lb : (1:ℝ)/2 < log b := by
    have q := lg (by decide : 0 < 2) (show 2 ≤ b by omega)
    norm_num at q
    linarith [Real.log_two_gt_d9]
  apply (log_lt_log_iff (Real.rpow_pos_of_pos (by exact_mod_cast hx) _)
    (by exact_mod_cast hb)).mp
  rw [log_rpow (by positivity),one_div,inv_mul_lt_iff₀ (by positivity)]
  have u := (h x a b H trivial).trans
    (mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith))
  linarith only [u,lb,mul_le_mul_of_nonneg_left
    (by linarith : 1 + log b ≤ 3 * log b) (abs_nonneg C)]

/-- Same predicate as Full 2 in Formal Conjectures, including zero. -/
def FullTwo (x : ℕ) := ∀ p ∈ x.primeFactors, p^2 ∣ x

theorem full_iff (x : ℕ) : FullTwo x ↔ Powerful x := by
  constructor
  · intro h p hp hd
    by_cases hz : x = 0
    · simp [hz]
    exact h p (Nat.mem_primeFactors.mpr ⟨hp,hd,hz⟩)
  · intro h p hp
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp hp
    exact h p pr dv

lemma full_infinite : (Set.ofPred FullTwo).Infinite := by
  have hm : StrictMono (fun i : ℕ => i^2) := by
    intro i j hij
    exact Nat.pow_lt_pow_left hij (by decide)
  apply (Set.infinite_range_of_injective hm.injective).mono
  rintro _ ⟨i,rfl⟩
  exact (full_iff _).mpr fun p hp dvd => pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow dvd) 2

theorem nth_of_gap (bound : PowerGap) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ,
      Nat.nth FullTwo (k+2) - Nat.nth FullTwo k > (Nat.nth FullTwo k : ℝ)^c := by
  obtain ⟨c,hc,g⟩ := bound
  refine ⟨c,hc,fun k => ?_⟩
  let n := Nat.nth FullTwo
  have mono : StrictMono n := Nat.nth_strictMono full_infinite
  have hn (i : ℕ) : Powerful (n i) := (full_iff _).mp (Nat.nth_mem_of_infinite full_infinite i)
  have h1 := mono (by omega : k < k+1)
  have h2 := mono (by omega : k+1 < k+2)
  have aux : (n k : ℝ)^c < (↑(n (k+2)-n k : ℕ) : ℝ) := by
    by_cases hz : n k = 0
    · rw [hz,Nat.cast_zero,Real.zero_rpow hc.ne']
      exact_mod_cast (by omega : 0 < n (k+2) - 0)
    · apply g (n k) (n (k+1)-n k) (n (k+2)-n k)
      refine ⟨by omega,by omega,by omega, hn _, ?_, ?_⟩
      · rw [Nat.add_sub_of_le h1.le]; exact hn _
      · rw [Nat.add_sub_of_le (h1.trans h2).le]; exact hn _
  first
  | exact aux
  | rw [Nat.cast_sub (h1.trans h2).le] at aux; exact aux

#print axioms powerGap_of_bounds
#print axioms nth_of_gap
end Erdos364
