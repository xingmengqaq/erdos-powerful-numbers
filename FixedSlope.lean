import TripleBase

/-! Exceptional lines are handled by ordinary effective abc at fixed exponents. -/
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Effective
open Erdos936 Real

namespace Erdos364

private lemma sandwich {x a b : ℝ} {n m t : ℕ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hab : a ≤ b)
    (h : n = m+t) (he : n*a = m*b) :
    ∃ L U : ℝ, L ≤ (x+a)^n * x^2 ∧ (x+a)^n * x^2 ≤ L+U ∧
      L ≤ x^t * (x+b)^m * x^2 ∧ x^t * (x+b)^m * x^2 ≤ L+U ∧
      U = (n:ℝ)^2*b^2*(x+b)^n := by
  have hb := ha.trans hab
  refine ⟨x^(n+2) + n*a*x^(n+1), (n:ℝ)^2*b^2*(x+b)^n, ?_⟩
  obtain ⟨lo,hi⟩ := expansion x a hx ha n
  have ua := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab 2)
    (sq_nonneg (n:ℝ)))
    (pow_le_pow_left₀ (add_nonneg hx ha) (add_le_add_right hab x) n)
    (by positivity) (by positivity)
  obtain ⟨lo',hi'⟩ := expansion x b hx hb m
  have ub : x^t*((m:ℝ)^2*b^2*(x+b)^m) ≤ (n:ℝ)^2*b^2*(x+b)^n := by
    calc
      _ = (m:ℝ)^2*b^2*((x+b)^m*x^t) := by ring
      _ ≤ _ := by
        rw [h, pow_add]
        exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
          (Nat.cast_nonneg m) (by exact_mod_cast Nat.le_add_right m t) 2) (sq_nonneg _))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx (by linarith) t)
            (by positivity)) (by positivity) (by positivity)
  have L : x^(n+2)+n*a*x^(n+1) = x^t*(x^(m+2)+m*b*x^(m+1)) := by
    rw [he, h, show m+t+2 = t+(m+2) by omega, show m+t+1 = t+(m+1) by omega,
      pow_add x t (m+2), pow_add x t (m+1)]
    ring
  refine ⟨by linarith only [lo], by linarith only [hi,ua], ?_, ?_, rfl⟩
  · linarith only [L,mul_nonneg (pow_nonneg hx t) lo']
  · linarith only [L,ub,mul_le_mul_of_nonneg_left hi' (pow_nonneg hx t)]

private lemma gap_aux {x a b n m t A B : ℕ} (_hx : 0 < x) (_ha : 0 < a)
    (hab : a < b) (h : n = m+t) (he : n*a = m*b)
    (ua : A = (x+a)^n) (ub : B = x^t*(x+b)^m) :
    ((↑(max A B - min A B : ℕ)) : ℝ) * (x:ℝ)^2 ≤ (n:ℝ)^2 * (b:ℝ)^2 * (↑(x+b) : ℝ)^n := by
  have eq : (n:ℝ)*a = m*(b:ℝ) := by exact_mod_cast he
  obtain ⟨L,U,u,v,w,z,rfl⟩ := sandwich (Nat.cast_nonneg (α:=ℝ) x)
    (Nat.cast_nonneg (α:=ℝ) a) (by exact_mod_cast hab.le : (a:ℝ) ≤ b) h eq
  rw [Nat.cast_sub (show min A B ≤ max A B by omega), Nat.cast_add]
  rcases le_total A B with q | q
  · rw [min_eq_left q,max_eq_right q,ua,ub]
    push_cast
    linarith only [u,z]
  · rw [min_eq_right q,max_eq_left q,ua,ub]
    push_cast
    linarith only [v,w]

lemma fixed (abc : LogRadicalBound) (n m : ℕ) (hm : 0 < m) (hmn : m < n) :
    Controlled (fun _ a b => n*a = m*b) := by
  let η := 1 / (4 * (n:ℝ))
  have hn : 0 < n := by omega
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ep : 0 < η := by unfold η; positivity
  have es : η < 1/2 := by
    unfold η
    rw [div_lt_iff₀ (by positivity : 0 < 4*(n:ℝ))]
    linarith
  have en : η * n = 1/4 := by unfold η; field_simp
  let K : ℝ := 2*log n + n*log 2 + log 2 + heightThreshold η
  have nn := log_natCast_nonneg n
  have pos : 0 ≤ K := by unfold K; positivity
  refine ⟨4*K + n + 8, ?_⟩
  intro x a b H he
  have hx := H.hx
  have ha := H.ha
  have hab := H.hab
  have hb : 0 < b := by omega
  have lb := log_natCast_nonneg b
  have nk := mul_nonneg pos lb
  have nb := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) lb
  by_cases small : b ≤ x
  swap
  · linarith only [lg hx (by omega : x ≤ b),pos,nk,hn',nb,lb]
  let t := n-m
  have nt : n = m+t := by unfold t; omega
  have ht : 0 < t := by omega
  let A := (x+a)^n
  let B := x^t*(x+b)^m
  have pa : 0 < A := by unfold A; positivity
  have pb : 0 < B := by unfold B; positivity
  by_cases equal : A = B
  · have dv : x ∣ A := equal.symm ▸ (show x ∣ B from dvd_mul_of_dvd_left
      (dvd_pow_self x ht.ne') _)
    have tmp : Nat.ModEq x A (a^n) := by
      have q := (dvd_refl x).modEq_zero_nat.add_right a
      rw [zero_add] at q
      exact q.pow n
    have dd : x ∣ a^n := Nat.modEq_zero_iff_dvd.mp (tmp.symm.trans dv.modEq_zero_nat)
    have low := lg hx ((Nat.le_of_dvd (pow_pos ha n) dd).trans (Nat.pow_le_pow_left hab.le n))
    rw [Nat.cast_pow,log_pow] at low
    linarith only [low,pos,nk,hn',lb]
  have pd : 0 < max A B - min A B := by omega
  have delta := log_le_log (mul_pos (by exact_mod_cast pd :
    (0:ℝ) < ↑(max A B - min A B : ℕ)) (pow_pos (by exact_mod_cast hx : (0:ℝ) < x) 2))
    (gap_aux hx ha hab nt he (A:=A) (B:=B) rfl rfl)
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_pow,log_pow] at delta
  have q := global_abc abc ep es pa pb equal
  have ru : log (radical A) = log (radical (x+a)) := log_r_pow _ hn
  have rv : log (radical B) ≤ log (radical x) + log (radical (x+b)) := by
    unfold B
    apply le_trans log_r_mul
    rw [log_r_pow x ht, log_r_pow (x+b) hm]
  have lo := lg (pow_pos hx n) ((Nat.pow_le_pow_left
    (show x ≤ x+a by omega) n).trans (le_max_left A B))
  rw [Nat.cast_pow, log_pow] at lo
  have hi := lg (show 0 < x+b by omega) (show x+b ≤ 2*x by omega)
  rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)] at hi
  have main : log x ≤ 4*K + 8*log b := by
    unfold K
    norm_num only [Nat.cast_ofNat] at delta
    linarith only [delta,q,ru,rv, sum_log_r H small,
      mul_le_mul_of_nonneg_left lo (by linarith : 0 ≤ 1-η),
      mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg (α:=ℝ) n),
      congrArg (fun t : ℝ => t * log x) en]
  linarith only [main,nk,nb,hn']

#print axioms fixed
end Erdos364
