import NearestPowerful
import OAI.NumberTheory.ABC.Effective.Main

/-! Instantiate the two deductions with the proved theorem from the solution module. -/
open Filter OAI.NumberTheory.ABC.Effective

namespace Erdos936

/-- A single explicit bound for all four clauses. -/
theorem uniform {n : ℕ} (hn : N ≤ n) :
    (¬ Powerful (2^n+1) ∧ ¬ Powerful (2^n-1)) ∧
    (¬ Powerful (n.factorial+1) ∧ ¬ Powerful (n.factorial-1)) :=
  uniform_of_log_radical log_radical_bound hn

theorem erdos_936.variants.two_pow_add_one :
    EventuallyNotPowerful (fun n => 2^n + 1) :=
  (eventually_ge_atTop N).mono fun _ hn => (uniform hn).1.1

theorem erdos_936.variants.two_pow_sub_one :
    EventuallyNotPowerful (fun n => 2^n - 1) :=
  (eventually_ge_atTop N).mono fun _ hn => (uniform hn).1.2

theorem erdos_936.variants.factorial_add_one :
    EventuallyNotPowerful (fun n => n.factorial + 1) :=
  (eventually_ge_atTop N).mono fun _ hn => (uniform hn).2.1

theorem erdos_936.variants.factorial_sub_one :
    EventuallyNotPowerful (fun n => n.factorial - 1) :=
  (eventually_ge_atTop N).mono fun _ hn => (uniform hn).2.2

/-- For each integer k ≥ 5, D > X^(1/2 - 2/k) after the stated cutoff.
This handles all nonzero shifts at once, on both sides. -/
theorem growing_gap {k n x y d : ℕ}
    (hk : 5 ≤ k) (hn : gapCutoff k ≤ n) (centre : x = 2^n ∨ x = n.factorial)
    (hy : 0 < y) (hd : 0 < d) (hs : x + d = y ∨ y + d = x) (power : Powerful y) :
    x^(k-4) < d^(2*k) :=
  gap_of_log_radical log_radical_bound hk hn centre hy hd hs power

theorem nearest_bounds {k n x : ℕ}
    (hk : 5 ≤ k) (hn : gapCutoff k ≤ n) (centre : x = 2^n ∨ x = n.factorial) :
    x^(k-4) < nearest x ^ (2*k) ∧ nearest x ^ 2 ≤ 4*x :=
  nearest_of_log_radical log_radical_bound hk hn centre

open scoped Topology

theorem nearest_limit (X : ℕ → ℕ) (centres : ∀ n, X n = 2^n ∨ X n = n.factorial) :
    Tendsto (fun n => Real.log (nearest (X n)) / Real.log (X n)) atTop (𝓝 (1/2 : ℝ)) :=
  limit_of_log_radical log_radical_bound X centres

#print axioms OAI.NumberTheory.ABC.Effective.log_radical_bound
#print axioms uniform
#print axioms erdos_936.variants.two_pow_add_one
#print axioms erdos_936.variants.two_pow_sub_one
#print axioms erdos_936.variants.factorial_add_one
#print axioms erdos_936.variants.factorial_sub_one
#print axioms growing_gap
#print axioms nearest_bounds
#print axioms nearest_limit

end Erdos936
