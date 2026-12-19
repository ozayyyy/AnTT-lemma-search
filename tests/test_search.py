import os, sys, tempfile, unittest
sys.path.insert(0, os.path.join(os.path.dirname(__file__), ".."))
from antt_lemma_search.cli import parse_file, build_index, search, render_html

FIXTURE = """-- Copyright 2026 Example
from std.Path use refl

pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub record Group (G : Type ℓ) : Type ℓ where
  pub ε : G
  pub assoc : (x y z : G) → (x · y) · z ≡ x · (y · z)

-- Nat.add_comm, commutativity of addition
abbrev pub add_comm : (n m : ℕ) → n + m ≡ m + n
add_comm n zero = refl

pub RingHom-ext {ℓ κ} :
    {R : Type ℓ} → (f g : R → R) → f ≡ g
RingHom-ext f g = refl

false true : Bool

mod Inner where
  pub hidden_lemma : (n : ℕ) → n ≡ n
  hidden_lemma n = refl

pub helper : ℕ → ℕ
helper n =
    let step : ℕ → ℕ
        step x = x
    step n
"""

class ParseTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.path = os.path.join(self.tmp.name, "src", "Nat.antt")
        os.makedirs(os.path.dirname(self.path))
        with open(self.path, "w", encoding="utf-8") as f:
            f.write(FIXTURE)
        self.decls = parse_file(self.path)
        self.by_name = {d["name"]: d for d in self.decls}

    def tearDown(self):
        self.tmp.cleanup()

    def test_data_and_constructors(self):
        self.assertEqual(self.by_name["ℕ"]["kind"], "data")
        self.assertEqual(self.by_name["zero"]["kind"], "constructor")
        self.assertEqual(self.by_name["suc"]["qualified"], "Nat.ℕ.suc")

    def test_record_fields(self):
        self.assertEqual(self.by_name["Group"]["kind"], "record")
        self.assertEqual(self.by_name["assoc"]["kind"], "field")
        self.assertEqual(self.by_name["assoc"]["qualified"], "Nat.Group.assoc")

    def test_theorem_doc_and_marks(self):
        d = self.by_name["add_comm"]
        self.assertEqual(d["kind"], "theorem")
        self.assertIn("commutativity", d["doc"])
        self.assertIn("abbrev", d["marks"])

    def test_multiline_signature(self):
        self.assertIn("f ≡ g", self.by_name["RingHom-ext"]["signature"])

    def test_multi_name_signature(self):
        self.assertIn("false", self.by_name)
        self.assertIn("true", self.by_name)

    def test_nested_module_qualifies(self):
        self.assertEqual(self.by_name["hidden_lemma"]["qualified"],
                         "Nat.Inner.hidden_lemma")

    def test_local_let_not_indexed(self):
        self.assertNotIn("step", self.by_name)

class SearchTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        p = os.path.join(self.tmp.name, "src", "Nat.antt")
        os.makedirs(os.path.dirname(p))
        with open(p, "w", encoding="utf-8") as f:
            f.write(FIXTURE)
        self.index, self.stats = build_index([self.tmp.name])

    def tearDown(self):
        self.tmp.cleanup()

    def test_exact_name_first(self):
        hits = search(self.index, "add_comm")
        self.assertEqual(hits[0]["name"], "add_comm")

    def test_dash_underscore_normalised(self):
        hits = search(self.index, "add-comm")
        self.assertEqual(hits[0]["name"], "add_comm")

    def test_type_pattern(self):
        hits = search(self.index, "_ + _ ≡ _ + _")
        self.assertEqual(hits[0]["name"], "add_comm")

    def test_arrow_type(self):
        hits = search(self.index, "ℕ → ℕ")
        names = [h["name"] for h in hits]
        self.assertIn("helper", names)

    def test_html_export(self):
        page = render_html(self.index)
        self.assertIn("add_comm", page)
        self.assertIn("<title>AnTT Lemma Search", page)

if __name__ == "__main__":
    unittest.main()
