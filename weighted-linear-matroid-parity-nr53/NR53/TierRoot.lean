import NR53.TierCommon
import NR53.FastRoot

/-! W.7. Exact choices and gain, including the cutoff case. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
section
open Matrix Finset Module Ordinary Skew
variable {F : Type} [Field F] {r p k : ℕ} {I : Type*}
open Ordinary.Route
namespace Loom
variable [DecidableEq F] {δ : ℝ} {x : Loom F} {L : ℕ} {y : Answer}

def upper (x : Loom F) (L : ℕ) := stop x.baseInput x.start L
def middle (x : Loom F) (L : ℕ) := follow x.baseInput x.start L
def bottom (x : Loom F) : Answer :=
  if h : 0 < x.r then Bottom.run ⟨x.state,valid x.tray x.sized,h⟩ else x.start

def profit (x : Loom F) (y : Answer) := additions x.baseInput x.start y
def length (x : Loom F) (y : Answer) := distance (givenPairs x.p x.k) (x.set y)
def From (x : Loom F) (L : ℕ) (y : Answer) := Exit x.baseInput x.start L y

theorem upper_spec (p : 0 < x.r) (L : ℕ) : x.From L (x.upper L) :=
  stopped (valid x.tray x.sized) p L

theorem middle_spec (p : 0 < x.r) (L : ℕ) : x.From L (x.middle L) :=
  follow_exit (valid x.tray x.sized) p L

theorem bottom_spec (p : 0 < x.r) : x.From x.r x.bottom := by
  rw [bottom,dite_eq_left p]
  exact Bottom.correct (F:=F) ⟨x.state,valid x.tray x.sized,p⟩

omit [Field F] [DecidableEq F] in
theorem loose_count (x : Loom F) : (loose x.r x.k).card = x.s := by
  have t : (givenPairs x.p x.k).card = x.k := by
    let f : ↥(givenPairs x.p x.k) ≃ Fin x.k :=
      ⟨fun i => ⟨i.val.val,given.mp i.property⟩,fun i => ⟨⟨i.val,i.isLt.trans_le x.sized.cols⟩,
        given.mpr i.isLt⟩,by intro i;rfl,by intro i;rfl⟩
    simpa only [Fintype.card_coe,Fintype.card_fin] using Fintype.card_congr f
  have q := x.sized.tall
  rw [t] at q
  unfold r at q ⊢
  omega

omit [DecidableEq F] in
theorem From.volume (e : x.From L y) : (x.left y).card + 2*x.profit y = x.s := by
  have a : 2*(x.set y).card+(x.left y).card = x.r := e.valid.2
  have b : 2*(givenPairs x.p x.k).card+(loose x.r x.k).card = x.r := x.sized.tall
  rw [loose_count] at b
  have j : pairsAt x.baseInput x.start = givenPairs x.p x.k := given_mask x.tray
  have g := e.gain
  rw [j] at g
  unfold profit additions
  rw [j]
  change (givenPairs x.p x.k).card ≤ (x.set y).card at g
  change (x.left y).card + 2*((x.set y).card-(givenPairs x.p x.k).card) = _
  omega

omit [DecidableEq F] in
theorem From.unchanged (e : x.From L y) (z : x.profit y = 0) : y = x.start :=
  e.strict (le_antisymm (Nat.sub_eq_zero_iff_le.mp z) e.gain)

omit [DecidableEq F] in
theorem From.cutoff (e : x.From L y) (p : 0 < L) :
    Best (x.baseInput,y) ∨ L ≤ x.length y ∧ 0 < x.profit y := by
  rcases e.goal with a | a
  · exact Or.inl a
  right
  constructor
  · rw [show pairsAt x.baseInput x.start = givenPairs x.p x.k from given_mask x.tray] at a
    exact a
  · by_contra! h
    rw [e.unchanged (Nat.eq_zero_of_le_zero h)] at a
    simp [distance] at a
    omega

end Loom
end

/-! Decoding ordinary calls stopped at a cutoff. The output remains a valid root choice even when a larger tie may exist. -/
section
open Finset Matrix Ordinary Skew Fan
variable {F I : Type} [Field F]
namespace Loom
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {B : Matrix I I F}
  {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
variable [Fintype I] [DecidableEq I]
variable {y : Answer} {L : ℕ}

structure Offered (a : ArrayFor d (Fin x.c) x.tray) (B : Matrix I I F) (y : Answer) : Prop where
  sub : x.left y ⊆ loose x.r x.k
  options : Arraying.allowed d (x.picked y)
  regular : NonsingularOn B (a.root (x.pureChoices y) (x.picked y) (x.left y))

theorem Describes.offered (v : Describes x d o a m) (alt : Alt B) (e : x.From L y) :
    Offered a B y := by
  have l : x.left y ⊆ loose x.r x.k := by
    have l : x.left y ⊆ singles (program x.tray) := e.units
    rwa [loose_mask] at l
  have u : Completed (content x.tray) (x.set y) (x.left y) := e.valid
  have f := (v.tagged.wired alt).choices u l
  obtain ⟨t,c⟩ := v.output y
  dsimp only at f
  rw [t,c] at f
  exact ⟨l,f.1,f.2⟩

theorem Describes.interval (v : Describes x d o a m) (alt : Alt B) (e : x.From L y)
    (p : 0 < L) :
    Offered a B y ∧ (BestRoot a B y ∨ L ≤ x.length y ∧ 0 < x.profit y) := by
  have w := v.offered alt e
  exact ⟨w,(e.cutoff p).imp_left (v.decode alt w.sub e.valid)⟩

theorem Describes.last (v : Describes x d o a m) (alt : Alt B) (e : x.From x.r y) :
    BestRoot a B y :=
  v.decode alt (v.offered alt e).sub e.valid (Ordinary.Route.Exit.best e)

end Loom
end

end NR53.Rack
