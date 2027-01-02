import NR15.Flag.AliasMark
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Splice
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run Finset NR15.Tier NR15.Root.DNS Numerical
open NR15.Flag.Ordered NR15.Flag.Ordered.Bottom
open scoped Classical
variable {F X : Type} [Field F] [DecidableEq F] {ι : Type} {T : ι → ℝ}
    {N k l m n : ℕ} {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ : Fold.Slot x} {c d : Bool} {I : Ids}
    {G L : Grid F} {a b : Mix.Shelf} {z : Wharf.Form F}

abbrev Input (F : Type) :=
  (Fold.Book F × ℕ) × (Mix.Shelf × Mix.Shelf) × Wharf.Form F × Grid F × Grid F
def join (x : Input F) := Mix.union x.2.1.1 x.2.1.2
def effect (x : Input F) := Mix.Relabel.copy x.2.1.1 x.2.1.2 (mark x.2.2.1) x.2.2.2.1
def carry (x : Input F) := Mix.Relabel.tests (audience x.1) x.2.1.2 (mark x.2.2.1) x.2.2.2.2
def add (x : Input F) := (join x,effect x,carry x)

structure Ready (x : Input F) (w : ℝ) : Prop where
  one : 1 ≤ w
  outer : ∀ c, ((Mix.get x.2.1.1 c).1:ℝ) ≤ w
  inner : ∀ c, ((Mix.get x.2.1.2 c).1:ℝ) ≤ w
  right : ∀ c, (Mix.area x.2.1.1 x.2.1.2 c:ℝ) ≤ w
  left : ∀ c, (Mix.area x.2.1.2 (join x) c:ℝ) ≤ w
  setup : ((2*x.1.1.2.1:ℕ):ℝ) ≤ w
  heard : (Tile.cells (audience x.1) (Mix.get x.2.1.2 false) : ℝ) ≤ w

theorem paid (u : ι → Input F) (ok : ∀ i, Ready (u i) (T i)) :
    Paid F u (add ∘ u) T := by
  have b : Budget T := fun i => (ok i).one
  have y := (Fixed.var (X:=Input F) (F:=F)).paid u b
  have a₁ := y.snd.fst.seq (Mix.union_paid b (fun i => (ok i).outer) (fun i => (ok i).inner))
  have a₂ := y.fst.seq (paid_audience b (fun i => (ok i).setup))
  have g := y.snd.snd.fst
  refine a₁.pair (Paid.pair ?_ ?_)
  · exact ((y.snd.fst.fst.pair a₁).pair
      (y.snd.fst.snd.pair (g.pair y.snd.snd.snd.fst))).seq
      (Mix.Relabel.paid_copy fixed_mark b (fun i => (ok i).right) (fun i => (ok i).left))
  exact ((a₂.pair y.snd.fst.snd).pair (g.pair y.snd.snd.snd.snd)).seq
    (Mix.Relabel.paid_tests fixed_mark b (fun i => (ok i).heard))

end NR15.Flag.Aux.Splice
