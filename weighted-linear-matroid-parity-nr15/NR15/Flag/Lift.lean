import NR15.Flag.Motion
import NR15.Digit.Bare
import NR53.RapidWalk
import NR53.FeedCost
import NR53.UncutThin

/-! A move needs the physical fields of the depot only. The index, rectangle,
and frame matrices in the specification of a move are never read here. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Motion
open NR53 NR53.Branched NR53.Front Phase NR53.Phys NR53.Phys.Uncut
variable {F : Type} [Field F] [DecidableEq F] {r p e : ℕ}
  {A : Mat F r p} {c : Fin p → ℤ} {x : Task F}

theorem Fits.sums (v : Fits A c e x) (s : Digit.Sums (frame x)) : Digit.Sums (result x) := by
  obtain ⟨n,_,_,_,_,_,_,_,_,_,_,g⟩ := v.prepared
  have l : (old x).1.1.1.1.1 = n := g.length
  have y := (Front.walk (g.stacked (horizon x))).sums fun i =>
    s i.val (i.isLt.trans_eq l.symm)
  intro i u
  change i < (endAt x).1.1.1.1.1 at u
  rw [v.unchanged,l] at u
  exact y ⟨i,u⟩

def input (x : Task F) := (x.1,Digit.bare x.2)


def area (x : Task F) := (Digit.width (frame x):ℝ)*((size x:ℝ)+1)

section
variable {I : Type*} {X : I → Task F} {T : I → ℝ}

theorem paid_clock (d : Budget T) (u : ∀ i, area (X i) ≤ T i) :
    Paid F (fun i => input (X i)) (fun i => thin (clock (X i))) T := by
  have a := Paid.input (F:=F) (a:=fun i => input (X i)) (T:=T)
  have y := a.snd.fst.snd.snd.fst
  have p := y.fst.fst.pair
    (a.fst.fst.pair (a.snd.fst.fst.snd.pair (y.fst.snd.pair a.fst.snd.snd.fst)))
  have q := p.seq (Forest.paid_raised d u)
  have k := q.pair a.fst.snd.fst
  have j := Fixed.var (F:=F) (X:=PricedData F × ℕ)
  have w := j.fst.pair ((Fixed.int 0).pair
    (((Fixed.num 2).times j.snd).pair (Fixed.num 0).empty))
  have l := w.pair ((Fixed.num 0).pair (Fixed.lit 0).empty.empty)
  exact (k.thenFixed l d).pair y.snd

theorem paid_stop (d : Budget T) (u : ∀ i, ((endAt (X i)).1.1.1.1.1:ℝ) ≤ T i) :
    Paid F (fun i => (thin (conclude (clock (X i))), (old (X i)).1.2))
      (fun i => Digit.skin (endAt (X i))) T :=
  paid_close (x:=fun i => thin (conclude (clock (X i)))) d u

end

end NR15.Flag.Motion
