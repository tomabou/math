import Rank2.Forest.SlotScan

/-! The guard selecting the empty update is supplied by the actual scan.
Old and newly included addresses use the two sides of a disjoint sum. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Space.Turn
open Matrix Code Run Rank2.Forest.Frame Rank2.Forest.Frame.Padding
open scoped Classical

variable {I J T K : Type} [Field K] [DecidableEq K]
    [Fintype I] [Fintype J] [Fintype T] [Online.Address I] [Online.Address J] [Online.Address T] [DecidableEq I] [DecidableEq J] [DecidableEq T]
    (a : Turn I J T) {A : Wire} {g : Gauge K} {x : A K} {h : ℕ}
    {Y : Matrix I J K} {Z : Matrix (I ⊕ T) J K}
    {y : Bank A I J} {z : Bank A (I ⊕ T) J}
    {F : Frame.Data a.Past J K} {r : Program.Input A a.Past J}

def updateIf (skip : Bool) (L : Frame.Labels a.Past J) (r : Program.Input A a.Past J)
    (y : Bank A I J) (z : Bank A (I ⊕ T) J) :
    Flow A (fun _ : Frame.Labels a.Next J => Program.Live a.Next J) :=
  if skip then
    .send (names a.exchange L) (prepare a.exchange (a.oldData y) r)
  else
    .keep (.matrix (a.leftData y))
      (batch a.exchange L (Bank.pull .fst (a.oldData y)) (r.pull .fst)
        (Code.get .snd) (Bank.pull .fst (a.rightData z)))


theorem computed (L : Frame.Labels a.Past J) (r : Program.Input A a.Past J)
    (y : Bank A I J) (z : Bank A (I ⊕ T) J) :
    a.updateIf (decide (Fintype.card a.Next = 0)) L r y z = a.update L r y z := by
  simp only [updateIf,Turn.update,decide_eq_true_eq]

omit [Online.Address J] [Fintype I] [Fintype T] [Online.Address I] [Online.Address T] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq T] in
theorem old_address (n : a.Next) :
    n ∈ Set.range a.keep ↔ Sum.elim (fun i => a.old (a.e i)) (fun _ => false) n.val = true := by
  constructor
  · rintro ⟨i,rfl⟩
    exact i.property
  rintro h
  rcases n with ⟨i|t,hi⟩
  · exact ⟨⟨i,h⟩,rfl⟩
  exact (Bool.false_ne_true h).elim

end Rank2.Forest.Space.Turn

namespace Rank2.Forest.Space.Renovate
open Matrix Code Run Internal Charge
open Rank2.Forest.Frame
open scoped Classical
variable {m p : ℕ} {I T : Type} {Y Z : Memory m p}
    {e : I → Line m} {q : T → Line m} (r : Renovate Y Z e q)
    [Fintype I] [Fintype T] [Online.Address I] [Online.Address T]

def applyGiven [DecidableEq I] [DecidableEq T] {A : Wire}
    (d : Donation.Selection r.home) (skip : Z.nodes → Bool) (l : Stands A Y e)
    (y : Bank A I (Line m)) (z : Bank A (I ⊕ T) (Line m)) :
    Flow A (fun v : Storage Z (Sum.elim e q) => v.wire) :=
  Flow.balanced (L := Names Z (Sum.elim e q)) (V := Bundle Z (Sum.elim e q))
    (fun j =>
      let s := Stands.readAt l (d.chosen j)
      (r.received d j).updateIf (skip j) s.labels s.view y z) (order Z)


theorem applyGiven_eq [DecidableEq I] [DecidableEq T] {A : Wire}
    (d : Donation.Selection r.home) (l : Stands A Y e)
    (y : Bank A I (Line m)) (z : Bank A (I ⊕ T) (Line m)) :
    r.applyGiven d (SlotScan.stop Z (Sum.elim e q)) l y z = r.applyFrom d l y z := by
  unfold applyGiven applyFrom
  congr 1
  funext j
  exact (r.received d j).computed _ _ _ _

end Rank2.Forest.Space.Renovate
