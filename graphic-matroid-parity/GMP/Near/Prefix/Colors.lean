import GMP.Near.Prefix.References

/-!
# Looking up colors by witness and by stable reference

The names may change upon a merge. Only their values in a fixed
world are read by these expressions. In particular, the lookup for
a stable reference is still required for deleted positions.
-/

namespace GMP.Near.Prefix

open GMP.Cost GMP.Queries.Digit GMP.Near.Fixed

structure Reader (E : Type) where
  read : E × ℕ → Run ℕ
  check : Expr Bit read

structure Palette (E : Type) where
  row : Reader E
  ref : Reader E

variable {E B : Type}

/-- The first lookup takes the encoded row number. Reference 0 is a
sentinel and carries no obligation. -/
structure Colors (p : Palette E) (W : World E) (n : ℕ) (key : ℕ → ℕ) : Prop where
  row : ∀ e, W.valid e → ∀ i, W.Known i → (p.row.read (e,i+1)).1 = W.color i
  ref : ∀ e, W.valid e → ∀ j, 0 < j → j ≤ n → (p.ref.read (e,j)).1 = key j

def Reader.input (a : Reader E) {f : B → E} (h : View Bit f) : Reader B :=
  ⟨fun v => a.read (f v.1,v.2),.input (.pair (.comp (.fst .arg) h) (.snd .arg)) a.check⟩

def Palette.input (p : Palette E) {f : B → E} (h : View Bit f) : Palette B :=
  ⟨p.row.input h,p.ref.input h⟩

def Palette.layer (p : Palette E) : Palette (E × Table) := p.input (.fst .arg)

def Palette.indirect (p : Palette E) : Palette (Links × E) := p.input (.snd .arg)

def Reader.value (a : Reader E) (z : E × ℕ) := (a.read z).1

def Reader.formula (a : Reader E) : Formula Bit a.value := Formula.lift a.check

def Reader.matches (a : Reader E) (z : E × ℕ × ℕ) :=
  decide (a.value (z.1,z.2.1) = a.value (z.1,z.2.2))

def Reader.compare (a : Reader E) : Formula Bit a.matches := by
  fixed_formula [a.formula]

variable {p : Palette E} {W : World E} {n A : ℕ} {key : ℕ → ℕ}

theorem Colors.layer (h : Colors p W n key) (d : Directory) (A : ℕ) :
    Colors p.layer (W.layer d A) n key :=
  ⟨fun e ok i k => h.row e.1 ok.1 i (ok.2.listed.known k),
    fun e ok => h.ref e.1 ok.1⟩

theorem Colors.indirect (h : Colors p W n key) {r : Links} (s : Points W r) :
    Colors p.indirect (W.indirect r) n key :=
  ⟨fun e ok i k => h.row e.2 ok.2 i (s.known k),fun e ok => h.ref e.2 ok.2⟩

theorem Colors.compare (h : Colors p W n key) (e) (ok : W.valid e)
    (i j) (hi : W.Known i) (hj : W.Known j) :
    (p.row.compare.run (e,i+1,j+1)).1 = true ↔ W.color i = W.color j := by
  rw [p.row.compare.value]
  simp only [Reader.matches,Reader.value,h.row _ ok i hi,h.row _ ok j hj,decide_eq_true_eq]

theorem Colors.references (h : Colors p W n key) (e) (ok : W.valid e)
    (i j) (hi : i ≤ n) (hj : j ≤ n) (si : 0 < i) (sj : 0 < j) :
    (p.ref.compare.run (e,i,j)).1 = true ↔ key i = key j := by
  rw [p.ref.compare.value]
  simp only [Reader.matches,Reader.value,h.ref _ ok i si hi,h.ref _ ok j sj hj,decide_eq_true_eq]

end GMP.Near.Prefix
