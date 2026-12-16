import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

from run_comparator import generate

ROOT = Path(__file__).resolve().parents[1]
SETUP = """import LongTails.Template

namespace LongTails.Setups.ComparatorTest
open OracleTemplate

abbrev spec : Setup where
  Params := Unit
  Public := Unit
  Instance _ := Nat
  Query _ := Unit
  Reply _ := Nat
  Output _ := Nat
  publicInput := id
  valid _ := True
  admissible _ target oracle := ∀ k q seed, oracle.answer k q seed = target
  successful _ target output _ := ∀ seed, output seed = target

end LongTails.Setups.ComparatorTest
"""
ALGORITHM = """noncomputable def algorithm : Algorithm Unit Nat Nat where
  State := Nat
  initial := fun _ => 0
  query := fun _ => (0, ())
  update := fun _ reply => reply
  output := id
"""
PROOF = """by
  refine ⟨fun _ => algorithm, ?_, ?_⟩
  · intro p hp I oracle ho
    dsimp only
    intro seed
    change oracle.answer _ _ _ = I
    exact ho _ _ _
  · intro p hp
    trivial
"""


class ChallengeGenerationTests(unittest.TestCase):
    def test_lower_bound_challenge(self):
        row = {
            "module": "LongTails.Theorems.Lower",
            "theorem": "LongTails.Theorems.Lower.result",
            "setup": "LongTails.Setups.ComparatorTest.spec",
            "budget": "LongTails.Theorems.Lower.budget",
            "online": False,
            "lower": True,
            "timed": False,
        }
        with tempfile.TemporaryDirectory() as directory:
            (config,) = generate([row], Path(directory))
            source = config.with_suffix(".lean").read_text()
            self.assertIn("import LongTails.TemplateLowerBound", source)
            self.assertIn("OracleTemplate.NonConvergence", source)
            self.assertIn("Fin S.numOracles → OracleTemplate.NatWithMinusOne", source)
            self.assertNotIn("LongTails.Proofs", source)
            self.assertNotIn("OracleTemplate.Convergence", source)

    def test_timed_challenge(self):
        row = {
            "module": "LongTails.Theorems.Timed",
            "theorem": "LongTails.Theorems.Timed.result",
            "setup": "LongTails.Setups.ComparatorTest.spec",
            "budget": "LongTails.Theorems.Timed.budget",
            "online": False,
            "lower": False,
            "timed": True,
            "bound_type": "Unit → DistributedTemplate.Time",
        }
        with tempfile.TemporaryDirectory() as directory:
            (config,) = generate([row], Path(directory))
            source = config.with_suffix(".lean").read_text()
            self.assertIn("DistributedTemplate.TimedConvergence", source)
            self.assertIn("Unit → DistributedTemplate.Time", source)
            self.assertNotIn("Fin S.numOracles", source)


class ComparatorTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.directory = tempfile.TemporaryDirectory(prefix="longtails-comparator-test-")
        cls.addClassCleanup(cls.directory.cleanup)
        cls.root = Path(cls.directory.name)
        # Isolate sources and build outputs while reusing the pinned dependencies.
        for name in (
            "lakefile.toml",
            "lake-manifest.json",
            "lean-toolchain",
            "run_comparator.py",
        ):
            shutil.copy2(ROOT / name, cls.root / name)
        for directory in ("tools", "LongTails/Setups", "LongTails/Theorems", ".lake"):
            (cls.root / directory).mkdir(parents=True, exist_ok=True)
        (cls.root / ".lake/packages").symlink_to(
            ROOT / ".lake/packages", target_is_directory=True
        )
        for name in (
            "tools/ConvergenceMetadata.lean",
            "LongTails/Template.lean",
            "LongTails/TemplateOnline.lean",
            "LongTails/TemplateLowerBound.lean",
            "LongTails/TemplateDistributed.lean",
        ):
            shutil.copy2(ROOT / name, cls.root / name)
        (cls.root / "LongTails/Setups/ComparatorTest.lean").write_text(SETUP)
        (cls.root / "LongTails/Setups/ComparatorOnlineTest.lean").write_text(
            SETUP.replace("LongTails.Template", "LongTails.TemplateOnline")
            .replace("ComparatorTest", "ComparatorOnlineTest")
            .replace("spec : Setup", "spec : OnlineSetup")
            .replace("publicInput := id", "publicInput := fun _ _ => ()")
            .replace("valid _ :=", "valid _ _ :=")
            .replace("admissible _ target", "admissible _ _ target")
            .replace(
                "successful _ target output _ := ∀ seed, output seed = target",
                "successful _ _ _ _ _ bound := 0 ≤ bound",
            )
        )

    def audit(
        self,
        name,
        *,
        budget="fun _ _ => 1",
        proof=PROOF,
        statement=None,
        extra="",
        rejection=None,
        online=False,
        bound_declaration=None,
    ):
        if statement is None:
            statement = (
                "OnlineConvergence spec budget" if online else "Convergence spec budget"
            )
        count_type = "NatWithMinusOne" if "NonConvergence" in statement else "Nat"
        source = f"""import LongTails.TemplateLowerBound
import LongTails.TemplateOnline
import LongTails.Setups.ComparatorTest
namespace LongTails.Theorems.{name}
open OracleTemplate LongTails.Setups.ComparatorTest
{ALGORITHM}
{extra}
noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → {count_type}) := {budget}
theorem result : {statement} := {proof}
end LongTails.Theorems.{name}
"""
        if online:
            source = (
                source.replace("ComparatorTest", "ComparatorOnlineTest")
                .replace("budget", "bound")
                .replace("S.Params → Fin S.numOracles → Nat", "S.Params → Horizon → ℝ")
            )
        if bound_declaration is not None:
            source = source.replace(
                "def bound : (let S := spec; S.Params → Horizon → ℝ)",
                f"def bound {bound_declaration}",
            )
        (self.root / f"LongTails/Theorems/{name}.lean").write_text(source)
        result = subprocess.run(
            [sys.executable, "run_comparator.py", f"{name}.lean"],
            cwd=self.root,
            stdout=subprocess.PIPE,
            stderr=subprocess.STDOUT,
            text=True,
            timeout=300,
        )
        if rejection is None:
            self.assertEqual(result.returncode, 0, result.stdout)
            self.assertIn("Checked 1 results and their budgets.", result.stdout)
        else:
            self.assertNotEqual(result.returncode, 0, result.stdout)
            self.assertIn(rejection, result.stdout)

    def test_timed_rejections(self):
        setup = """import LongTails.TemplateDistributed
namespace LongTails.Setups.ComparatorTimedTest
open DistributedTemplate
abbrev spec : Setup where
  Params := Unit
  Public := Unit
  numWorkers _ := 1
  Instance _ := Unit
  ComputeQuery _ := Unit
  ComputeReply _ := Unit
  CommReply _ := Unit
  Output _ := Unit
  publicInput := id
  valid _ := True
  admissible _ _ _ := True
  successful _ _ _ _ := True
end LongTails.Setups.ComparatorTimedTest
"""
        (self.root / "LongTails/Setups/ComparatorTimedTest.lean").write_text(setup)
        for name, budget, statement, proof, rejection in (
            (
                "TimedMissingProof",
                "fun _ => 0",
                "TimedConvergence spec budget",
                "by sorry",
                "Illegal axiom detected: 'sorryAx'",
            ),
            (
                "TimedMissingBudget",
                "by sorry",
                "TimedConvergence spec budget",
                "by sorry",
                "Illegal axiom detected: 'sorryAx'",
            ),
            (
                "TimedExtraHypothesis",
                "fun _ => 0",
                "False → TimedConvergence spec budget",
                "by intro h; exact h.elim",
                "without extra hypotheses",
            ),
        ):
            with self.subTest(name=name):
                source = f"""import LongTails.Setups.ComparatorTimedTest
namespace LongTails.Theorems.{name}
open DistributedTemplate LongTails.Setups.ComparatorTimedTest
noncomputable def budget : Unit → Time := {budget}
theorem result : {statement} := {proof}
end LongTails.Theorems.{name}
"""
                (self.root / f"LongTails/Theorems/{name}.lean").write_text(source)
                result = subprocess.run(
                    [sys.executable, "run_comparator.py", f"{name}.lean"],
                    cwd=self.root,
                    stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT,
                    text=True,
                    timeout=300,
                )
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertIn(rejection, result.stdout)

    def test_minus_one_lower_bound(self):
        self.audit(
            "MinusOne",
            budget="fun _ _ => ⊥",
            statement="NonConvergence spec budget",
            proof="""by
  intro _ _ _ _ b hb
  exact (WithBot.not_coe_le_bot (b 0) (hb 0)).elim""",
        )

    def test_lower_bound_rejections(self):
        for name, statement, proof, rejection in (
            (
                "LowerMissingProof",
                "NonConvergence spec budget",
                "by sorry",
                "Illegal axiom detected: 'sorryAx'",
            ),
            (
                "LowerExtraHypothesis",
                "False → NonConvergence spec budget",
                "by intro h; exact h.elim",
                "without extra hypotheses",
            ),
            (
                "LowerNegation",
                "¬ Convergence spec budget",
                "by sorry",
                "expected exactly one public result",
            ),
        ):
            with self.subTest(name=name):
                self.audit(name, statement=statement, proof=proof, rejection=rejection)

    def test_online_results(self):
        proof = "by exact ⟨fun _ => algorithm, fun _ _ _ _ _ _ => zero_le_one, fun _ _ _ => trivial⟩"
        for name, budget, body, statement, rejection in (
            (
                "OnlineValid",
                "fun _ _ => 1",
                proof,
                "OnlineConvergence spec budget",
                None,
            ),
            (
                "OnlineMissingProof",
                "fun _ _ => 1",
                "by sorry",
                "OnlineConvergence spec budget",
                "Illegal axiom detected: 'sorryAx'",
            ),
            (
                "OnlineMissingBound",
                "by sorry",
                "by sorry",
                "OnlineConvergence spec budget",
                "Illegal axiom detected: 'sorryAx'",
            ),
            (
                "OnlineExtraHypothesis",
                "fun _ _ => 1",
                "by intro h; exact h.elim",
                "False → OnlineConvergence spec budget",
                "without extra hypotheses",
            ),
        ):
            with self.subTest(name=name):
                self.audit(
                    name,
                    budget=budget,
                    proof=body,
                    statement=statement,
                    rejection=rejection,
                    online=True,
                )

    def test_online_explicit_bound_parameters(self):
        self.audit(
            "OnlineExplicitBound",
            online=True,
            bound_declaration="(_p : Unit) (_T : Horizon) : ℝ",
            budget="1",
            proof="by exact ⟨fun _ => algorithm, fun _ _ _ _ _ _ => zero_le_one, fun _ _ _ => trivial⟩",
        )

    def test_mixed_protocols_fail(self):
        for name, online, statement, budget in (
            (
                "SetupWithOnlineConvergence",
                False,
                "OnlineConvergence spec budget",
                "fun _ _ => 1",
            ),
            (
                "OnlineSetupWithConvergence",
                True,
                "Convergence spec budget",
                "fun _ _ => 1",
            ),
            (
                "SetupWithOnlineBound",
                False,
                None,
                "fun (_ : Unit) (_ : Horizon) => (1 : ℝ)",
            ),
            (
                "OnlineSetupWithOracleBudget",
                True,
                None,
                "fun (_ : Unit) (_ : Fin 1) => (1 : ℕ)",
            ),
        ):
            with self.subTest(name=name):
                self.audit(
                    name,
                    online=online,
                    statement=statement,
                    budget=budget,
                    proof="by sorry",
                    rejection="mismatch",
                )

    def test_online_hidden_axiom_in_bound(self):
        self.audit(
            "OnlineBoundAxiom",
            online=True,
            extra="axiom invented : ℝ",
            budget="fun _ _ => 1 + (invented - invented)",
            proof="""by
  unfold budget
  simp only [sub_self, add_zero]
  exact ⟨fun _ => algorithm, fun _ _ _ _ _ _ => zero_le_one, fun _ _ _ => trivial⟩
""",
            rejection="Illegal axiom detected: 'LongTails.Theorems.OnlineBoundAxiom.invented'",
        )

    def test_valid_one_call_result(self):
        self.audit("Valid")

    def test_valid_two_call_result(self):
        self.audit(
            "ValidTwoCalls",
            budget="fun _ _ => 2",
            proof="""by
  refine ⟨fun _ => algorithm, ?_, ?_⟩
  · intro p hp I oracle ho
    dsimp only
    intro seed
    change oracle.answer _ _ _ = I
    exact ho _ _ _
  · intro p hp
    trivial
""",
        )

    def test_insufficient_budget(self):
        self.audit(
            "InsufficientBudget",
            budget="fun _ _ => 0",
            rejection="not definitionally equal",
        )

    def test_missing_proof(self):
        self.audit(
            "MissingProof",
            proof="by sorry",
            rejection="Illegal axiom detected: 'sorryAx'",
        )

    def test_missing_budget(self):
        self.audit(
            "MissingBudget",
            extra="noncomputable def missing : Nat := by sorry",
            budget="fun _ _ => 1 + (missing - missing)",
            proof=PROOF.replace(
                "by\n",
                "by\n  unfold budget\n  simp only [Nat.sub_self, Nat.add_zero]\n",
                1,
            ),
            rejection="Illegal axiom detected: 'sorryAx'",
        )

    def test_hidden_axiom_in_proof(self):
        self.audit(
            "HiddenAxiom",
            extra="axiom invented : False\nlemma helper : False := invented",
            proof="by exact helper.elim",
            rejection="Illegal axiom detected: 'LongTails.Theorems.HiddenAxiom.invented'",
        )

    def test_hidden_axiom_in_budget(self):
        self.audit(
            "BudgetAxiom",
            extra="axiom invented : Nat",
            budget="fun _ _ => 1 + (invented - invented)",
            proof=PROOF.replace(
                "by\n",
                "by\n  unfold budget\n  simp only [Nat.sub_self, Nat.add_zero]\n",
                1,
            ),
            rejection="Illegal axiom detected: 'LongTails.Theorems.BudgetAxiom.invented'",
        )

    def test_extra_hypothesis(self):
        self.audit(
            "ExtraHypothesis",
            statement="False → Convergence spec budget",
            proof="by intro h; exact h.elim",
            rejection="without extra hypotheses",
        )

    def test_unrelated_theorem(self):
        self.audit(
            "Unrelated",
            statement="True",
            proof="by trivial",
            rejection="expected exactly one public result, found 0",
        )


if __name__ == "__main__":
    unittest.main()
