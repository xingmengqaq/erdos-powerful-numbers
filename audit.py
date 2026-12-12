"""Run after the build with 'lake env python audit.py'."""
import re
import subprocess
import sys

THEOREMS = {
    "Erdos364": [
        "OAI.NumberTheory.Vojta.Unbounded.LinearForms.jointRadicalBound",
        "OAI.NumberTheory.ABC.Effective.log_radical_bound",
        "Erdos364.three_powerful",
        "Erdos364.erdos_364.variants.strong",
    ],
    "Erdos936": [
        "Erdos936.uniform",
        "Erdos936.erdos_936.variants.two_pow_add_one",
        "Erdos936.erdos_936.variants.two_pow_sub_one",
        "Erdos936.erdos_936.variants.factorial_add_one",
        "Erdos936.erdos_936.variants.factorial_sub_one",
        "Erdos936.growing_gap",
        "Erdos936.nearest_bounds",
        "Erdos936.nearest_limit",
    ],
    "TwoTriples": [
        "TwoTriples.first",
        "TwoTriples.second",
        "TwoTriples.question_one",
    ],
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def main():
    modules = sys.argv[1:] or list(THEOREMS)
    if any(m not in THEOREMS for m in modules):
        raise SystemExit("Choose modules from " + ", ".join(THEOREMS))
    names = [name for module in modules for name in THEOREMS[module]]
    source = "".join(f"import {m}\n" for m in modules)
    if "Erdos364" in modules:
        # Check the original two-argument definition and proof binder by conversion.
        source += """
namespace TargetCheck
def Full (k n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p^k ∣ n
abbrev Powerful : ℕ → Prop := Full 2
example : ∃ (c : ℝ) (_h : c > 0), ∀ (k : ℕ),
    Nat.nth Powerful (k + 2) - Nat.nth Powerful k > (Nat.nth Powerful k : ℝ) ^ c :=
  Erdos364.erdos_364.variants.strong
end TargetCheck
"""
    source += "".join(f"#print axioms {name}\n" for name in names)
    process = subprocess.run(["lean", "--stdin"], input=source, encoding="utf-8",
                             stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    print(process.stdout, end="")
    process.check_returncode()
    for name in names:
        match = re.search(r"'" + re.escape(name) + r"'\s+depends on axioms:\s*\[([^]]*)\]",
                          process.stdout)
        if not match:
            raise SystemExit(f"No axiom list found for {name}")
        unexpected = set(item.strip() for item in match[1].split(",")) - ALLOWED
        if unexpected:
            raise SystemExit(f"Unexpected axioms for {name} = {sorted(unexpected)}")
    print(f"Checked {len(names)} declarations.")


if __name__ == "__main__":
    main()
