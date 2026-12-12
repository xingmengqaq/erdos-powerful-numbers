import TripleBound
import OAI.NumberTheory.ABC.Effective.Main
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds

/-! The power-gap conjecture attributed to Erdős [Er76d], the named strong
variant of Problem 364. This does not settle the existence of a single
triple of consecutive positive powerful integers. -/

open OAI.NumberTheory.ABC.Effective
open OAI.NumberTheory.Vojta.Unbounded.LinearForms
open Erdos936

namespace Erdos364

/-- A single positive exponent for every triple of distinct positive
powerful numbers, including triples of bounded size. -/
theorem three_powerful :
    ∃ c : ℝ, 0 < c ∧ ∀ x y z : ℕ, 0 < x → x < y → y < z →
      Powerful x → Powerful y → Powerful z → (x:ℝ)^c < (z:ℝ) - x := by
  obtain ⟨c,hc,g⟩ := powerGap_of_bounds log_radical_bound jointRadicalBound
  refine ⟨c,hc,fun x y z hx hy hz px py pz => ?_⟩
  have h : Triple x (y-x) (z-x) := by
    refine ⟨hx, by omega, by omega, px, ?_, ?_⟩
    · rw [Nat.add_sub_of_le hy.le]; exact py
    · rw [Nat.add_sub_of_le (hy.trans hz).le]; exact pz
  simpa only [Nat.cast_sub (hy.trans hz).le] using g x (y-x) (z-x) h

/-- The indexing convention and prime-factor predicate match the strong
variant of problem 364 in Formal Conjectures. -/
theorem erdos_364.variants.strong :
    ∃ (c : ℝ) (_h : c > 0), ∀ k : ℕ,
      Nat.nth FullTwo (k+2) - Nat.nth FullTwo k > (Nat.nth FullTwo k : ℝ)^c := by
  obtain ⟨c,hc,h⟩ := nth_of_gap (powerGap_of_bounds log_radical_bound jointRadicalBound)
  exact ⟨c,hc,h⟩

#print axioms OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound
#print axioms OAI.NumberTheory.ABC.Effective.log_radical_bound
#print axioms three_powerful
#print axioms erdos_364.variants.strong

end Erdos364
