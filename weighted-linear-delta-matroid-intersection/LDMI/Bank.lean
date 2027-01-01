import LDMI.Solve
import LDMI.Lift

/-! Supply two banks, one for a bud and its tip and the other for
the transient copies used during a pivot. Only the first is allocable.
Changing the reserve leaves the optimization specification unchanged. -/
open Finset Sum
namespace LDMI.Reduction

abbrev Arena (E X Y B : Type*) := Vertex E X Y (B ⊕ B)

variable {E X Y B K W : Type*} [DecidableEq E] [LinearOrder X] [LinearOrder Y] [DecidableEq B]
  [Fintype E] [Fintype X] [Fintype Y] [Fintype B]
  [Field K] [Field W] [LinearOrder W] [IsStrictOrderedRing W]
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1200
set_option maxHeartbeats 1000000

def reflect : Arena E X Y B → Arena E X Y B := Sum.map id (Sum.map Sum.swap Sum.swap)
def reserve (E X Y B : Type*) [Fintype B] : Finset (Arena E X Y B) :=
  (∅ : Finset (Main E X Y)).disjSum ((univ.disjSum ∅).disjSum ∅)

variable (B) (I : Input E X Y K W)
def supply : Problem (Arena E X Y B) K W :=
  { reduce (B ⊕ B) I with f := { frame (B ⊕ B) I with bank := reserve E X Y B } }

theorem supply_frame : (supply B I).f.Ok := by
  have g := frame_ok (B ⊕ B) I
  have s : (supply B I).f.bank ⊆ (frame (B ⊕ B) I).bank := by
    rintro (_|((_|_)|_)) <;> simp [supply,reserve,frame]
  exact ⟨g.inv,g.paired,g.sep,g.fresh.mono_left ((frame (B ⊕ B) I).aux_mono s),
    g.tags.mono s (image_mono _ s)⟩

theorem supply_ok (h : I.Good) : (supply B I).Good :=
  ⟨supply_frame B I,(good (B ⊕ B) I h).alt,(good (B ⊕ B) I h).nonneg⟩

theorem supply_spec {y : Option (Finset (Arena E X Y B))} (h : (supply B I).Spec y) :
    (reduce (B ⊕ B) I).Spec y := by
  cases y <;> exact h

theorem mirror : Mirror (supply B I).f reflect := by
  have a := supply_frame B I
  constructor
  · rintro (_|((_|_)|(_|_))) <;> rfl
  intro i
  rw [Frame.live,Frame.core,a.aux_iff,mem_union,mem_union,a.aux_iff]
  rcases i with _|((_|_)|(_|_)) <;>
    simp [supply,frame,reserve,mate,reflect,selected,required]

theorem large (sz : 12 * (Fintype.card E + Fintype.card X + Fintype.card Y) < Fintype.card B) :
    Roomy (supply B I).f := by
  have r : (supply B I).f.real.card =
      2 * (Fintype.card E + Fintype.card X + Fintype.card Y) :=
    (sizes (B ⊕ B) I).2.1
  have a : (supply B I).f.bank.card = Fintype.card B := by simp [supply,reserve]
  rw [Roomy,r,a]; omega

variable [DecidableEq K]
def compute (w : Sweep (Arena E X Y B)) (base : Arena E X Y B) :=
  answer (B ⊕ B) I (w.solve base (supply B I) reflect)

theorem compute_spec (sz : 12 * (Fintype.card E + Fintype.card X + Fintype.card Y) <
    Fintype.card B) (w : Sweep (Arena E X Y B)) (base : Arena E X Y B) (h : I.Good) :
    I.Spec (compute B I w base) :=
  answer_spec (B ⊕ B) I h
    (supply_spec B I (w.solve_spec base (supply_ok B I h) (large B I sz) (mirror B I)))

end LDMI.Reduction
