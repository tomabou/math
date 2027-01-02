import NR15.Journal.Leaf

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Journal

open NR53 NR53.Wedge NR53.Wedge.Spin NR15.Ridge NR15.Crown NR15.Tower Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n k l m d t w r e o u : ℕ}
  {i j x : Fin n} {a b c : Deck F n} {π ρ σ : Fin n → ℤ} {χ : Fin n → Bool}
  {f : ℕ → ℕ} {κ : Archive F (Fin n)} {L L₁ L₂ : List (Stroke F n)} {X : List (Fin n)}
  {α : Spin.Structure (Fin n)} {p : Mouth.Scale} {g : Fin n → ℕ}

variable {v : ℕ → ℕ} {y : Deck F n} {L₃ : List (Stroke F n)}


open NR15.Mouth NR15.Avenue
variable {P : Ridge.Layer n → Prop} {E : Finset ℕ} {r₀ : Stroke F n} {N R H D h : ℕ}
variable {K V J U : ℕ} {δ : ℝ}

variable {G : Matrix (Fin n) (Fin n) F} {z₀ z₁ : Glass F} {price : Mem ℤ}
  {A : Grid F} {Y : ℕ → Fin n → F}

open NR53.Front NR53.Phys NR15.Volume
variable {z z' z'' : Cabinet F} {m₀ m₁ m₂ : Mem ℕ}
 {ι : Type*} {T : ι → ℝ} {G₁ G₂ : Matrix (Fin n) (Fin n) F}


abbrev Pair (F : Type) := (ℕ × Cabinet F) × Mem ℕ

def levels (n : ℕ) (z : Cabinet F) := tab 0 n fun i => (z.2 i).2.1
def meet (n : ℕ) (m₀ m₁ : Mem ℕ) := tab 0 n fun i => min (m₀ i) (m₁ i)
def depth (n : ℕ) (z : Cabinet F) (m₀ : Mem ℕ) :=
  tab 0 n fun i => (z.2 i).2.1 - m₀ i
def showGlass (n : ℕ) (z : Cabinet F) (m₀ : Mem ℕ) := glass n z (depth n z m₀)

theorem pay_levels (v : ι → ℕ × Cabinet F) (b₀ : Budget T)
    (r₁ : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => levels (v i).1 (v i).2) T := by
  have x := Fixed.var (F:=F) (X:=(ℕ × Cabinet F) × ℕ)
  exact Fixed.left.payTab (.num 0) (x.fst.snd.snd.get x.snd).snd.fst v b₀ r₁

theorem pay_meet (v : ι → ℕ × Mem ℕ × Mem ℕ) (b₀ : Budget T)
    (r₁ : ∀ i, ((v i).1:ℝ) ≤ T i) :
    Paid F v (fun i => meet (v i).1 (v i).2.1 (v i).2.2) T := by
  have x := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ × Mem ℕ) × ℕ)
  exact Fixed.left.payTab (.num 0)
    (Run.smaller (x.fst.snd.fst.get x.snd) (x.fst.snd.snd.get x.snd)) v b₀ r₁

theorem pay_show (v : ι → Pair F) (b₀ : Budget T)
    (r₁ : ∀ i, ((v i).1.1:ℝ) ≤ T i) :
    Paid F v (fun i => showGlass (v i).1.1 (v i).1.2 (v i).2) T := by
  have y := Fixed.var (F:=F) (X:=Pair F)
  have e : Fixed F (fun x : Pair F × ℕ =>
      (x.1.1.2.2 x.2).2.1 - x.1.2 x.2) := by circuit
  have a := Paid.input (F:=F) (a:=v) (T:=T)
  have g := a.fst.snd
  exact (a.fst.fst.pair g.fst.fst.fst.fst.snd.fst).pair
    (g.snd.pair (y.fst.fst.payTab (.num 0) e v b₀ r₁))


end NR15.Journal
