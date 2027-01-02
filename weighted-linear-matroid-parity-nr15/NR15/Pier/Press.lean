import NR15.Pier.Basic

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Pier

open NR53 NR53.Phys NR53.Front NR53.Branched NR53.Branched.Restart
open NR53.Substitute.Pool NR15.Flag NR15.Tier NR15.Tier.Market NR15.Cedar Finset
open NR15.Root.High NR15.Flag.Aux.Epoch
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Digit.Stage F} {s y : Digit.Frame F} {u : Ordinary.Answer}
  {b m n h k N M D G H Q g j c : ℕ} {o : Root.Output} {grid : Grid F}
  {a₀ : Body F} {r p : ℕ} {J K : Selection p} {S T : Selection r}


open NR15.Root.High.Glide

namespace Item
variable (x : Attempt F c)
abbrev t₁ := x.v.t
abbrev s₁ := x.v.x
def G₁ := batch (t₁ x) + 4 * x.count

theorem small : Renew.Small (s₁ x) (Study.span (t₁ x)) :=
  x.valid.fresh.light (Study.sup _).2.2.1 (x.v.marked.stored.full.reader_ready x.v.marked.sums)

theorem room : 13 * (Digit.width (s₁ x)+1) ≤ buffer (t₁ x) := by
  apply le_trans _ (buffer_N _)
  have w := widens (t₁ x)
  have h := x.valid.fresh.span
  have i := (Study.sup (t₁ x)).2.2.1
  change Digit.width (s₁ x) ≤ Study.span (t₁ x) at h
  omega

theorem press (d : 0 < δ) :
    Press.Ready δ (t₁ x) (s₁ x) (Crest.answer (t₁ x) (s₁ x) x.o)
      (batch (t₁ x)) (G₁ x) (buffer (t₁ x)) (depth (t₁ x)) := by
  have a := x.v.marked.permitted x.correct
  let t := t₁ x
  refine ⟨a,d,batch_lo t,(width_floor t).trans (buffer_N t),
    Nat.add_le_add_left (count x.v.marked x.correct) _,
    ⟨_,(span_le t).trans (buffer_N t),small x,buffer_small t⟩,
    ⟨total (size t),rank (size t),radius (size t),(sized t).pos,?_,?_⟩⟩
  · have l := radius_le t x.valid.clock
    have w := Rounds.key_sound a.initial.full.ready a.initial.ordered
    have k := x.valid.stored
    intro i
    refine (count_bound (N:=wide t) (R:=high t) (L:=(stretch t)^2) w k.depth l i).trans
      ((x.valid.tall i).trans ?_)
    change 16 * threshold t x.v.j ≤ Glide.depth t
    unfold Glide.depth;omega
  have r := (sized t).threshold_pos
  change 8*(radius (size t)+1)+5+Glide.depth t ≤ Glide.batch t
  unfold Glide.depth Glide.batch
  omega

theorem start (d : 0 < δ) :
    Firth.Ready δ (t₁ x) (s₁ x) x.o (buffer (t₁ x)) (batch (t₁ x))
      (G₁ x) (depth (t₁ x)) x.v.K :=
  Firth.ready x.v.marked x.correct x.valid.clean x.valid.canonical x.valid.distinct
    (press x d) (room x) x.valid.stored

end Item

end NR15.Pier
