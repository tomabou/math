import NR53.Threading
import NR53.Loom

/-! P.9. The choice sets are read straight from the output mask;
neither reversing the auxiliary construction nor searching for the
identity of a shared block requires another solve. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan
variable {F I : Type} [Field F]

namespace Loom
variable {x : Loom F} {d : Fan I (Fin x.a) (Fin x.h)} {B : Matrix I I F}
  {m : Format I (Key (Fin x.a) (Fin x.h)) F B x.2.1}
  {o : x.Index d} {a : ArrayFor d (Fin x.c) x.tray}
variable [Fintype I] [DecidableEq I]

def picked (x : Loom F) (y : Answer) : Set (Fin x.a) :=
  {j | y.1 (x.k+j.val) = true}

def pureChoices (x : Loom F) (y : Answer) : Set (Fin x.c) :=
  {j | y.1 (x.k+x.a+j.val) = true}

def left (x : Loom F) (y : Answer) : Selection x.r := singles ((program x.tray).1,y)

def BestRoot (a : ArrayFor d (Fin x.c) x.tray) (B : Matrix I I F) (y : Answer) :=
  x.left y ⊆ loose x.r x.k ∧
  Arraying.allowed d (x.picked y) ∧ NonsingularOn B
    (a.root (x.pureChoices y) (x.picked y) (x.left y)) ∧
  ∀ V, a.reaches B V → (x.left y).card ≤ V.card

def set (x : Loom F) (y : Answer) : Selection x.p := (program x.tray).1.decode y.1

@[simp] theorem member (x : Loom F) (y : Answer) (i : Fin x.p) : i ∈ x.set y ↔ y.1 i.val := by
  change i ∈ univ.filter (fun j : Fin x.p => y.1 j.val) ↔ _
  exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ i,h⟩⟩

omit [Fintype I] [DecidableEq I] in
theorem Describes.output (v : Describes x d o a m) (y : Answer) :
    let L := a.change (givenPairs x.p x.k) (x.set y)
    Arraying.direct L = x.pureChoices y ∧ Arraying.optionPart L = x.picked y := by
  constructor
  · ext j
    change Arraying.toggle (givenPairs x.p x.k) (x.set y)
      (a.pair (.inr (.inr (.inr j)))) ↔ _
    rw [v.address]
    simp [Arraying.toggle,mem_sdiff,o.pure,pureChoices,show ¬ x.k+x.a+j.val < x.k by omega]
  · ext j
    change Arraying.toggle (givenPairs x.p x.k) (x.set y)
      (a.pair (.inr (.inr (.inl j)))) ↔ _
    rw [v.address]
    simp [Arraying.toggle,mem_sdiff,o.axis,picked]

theorem Describes.decode (v : Describes x d o a m) (alt : Alt B)
    {y : Answer} (l : x.left y ⊆ loose x.r x.k)
    (u : Completed (content x.tray) (x.set y) (x.left y))
    (z : ∀ W, Free (content x.tray) W → W.card ≤ (x.set y).card) :
    BestRoot a B y := by
  have q := v.tagged.wired alt
  have f := q.choices u l
  have p := q.maximum u l z
  obtain ⟨t,c⟩ := v.output y
  dsimp only at f
  rw [t,c] at f
  refine ⟨l,f.1,f.2,?_⟩
  intro V h
  have g : (loose x.r x.k \ V).card ≤ (loose x.r x.k \ x.left y).card := p.2.2 _ h
  have := card_sdiff_add_card_eq_card (show V ⊆ loose x.r x.k from h.1)
  have := card_sdiff_add_card_eq_card l
  omega

variable [DecidableEq F]

end Loom
end NR53.Rack
