import Rank2.Forest.Draft
import Rank2.Forest.Renewal

/-!
# Paid selection of oriented joins and canonical pivots
One ordered edge pair is tested per old component. The possible
new edges are fixed before reading the two orientations.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Circuit Run
open scoped Classical

variable {m p w h c : ℕ} {K : Type} [Field K] [DecidableEq K]
    {A : Wire} {x : A K} {g : Gauge K}
    {Y : Memory m p} {L : Expansion m p} {J : Journal Y}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {S : Y.Stamps} {q : Reader A (Key m (Channel p) Unit)}

def work (w : ℕ) := 108*(w+3)+4
def peak (h : ℕ) := 108*(h+7)+2

def edgeTest (q : Reader A (Key m (Channel p) Unit)) (a b : Fin m) :=
  Branch.nz ((Circuit.edge Board.live a b).eval q)

theorem edge_checked (hq : Supplies g q x (Board.place C R v u).read w h) (a b : Fin m) :
    Meets ((edgeTest q a b).run (height g) x)
      (decide (orient C (R*v) a b ≠ 0)) (work w) (peak h) := by
  have hh := Circuit.Sum.flag_bound hq (edge_weight (c := Board.live) (i := a) (j := b))
  simpa only [edge_value,Board.current,Board.core,edgeTest,work,peak] using hh

def check (q : Reader A (Key m (Channel p) Unit)) (S : Y.Stamps)
    (i : Y.nodes) : Select A Bool :=
  match (S i).edge with
  | none => .label false
  | some (a,b) => .branch (bothTrue (edgeTest q a b) (edgeTest q b a))
      (.label true) (.label false)

def joinWork (w : ℕ) := work w+(work w+2)+1

theorem checked (hq : Supplies g q x (Board.place C R v u).read w h) (S : Y.Stamps)
    (i : Y.nodes) :
    Selects g (check q S i) x (fun t => ∀ a b, (S i).edge = some (a,b) →
      (t = true ↔ orient C (R*v) a b ≠ 0 ∧ orient C (R*v) b a ≠ 0))
      (joinWork w) (peak h) := by
  unfold check
  cases he : (S i).edge with
  | none => exact Selects.label (by simp)
  | some e =>
    obtain ⟨a,b⟩ := e
    have hh := bothTrue_meets (edge_checked hq a b) (edge_checked hq b a)
    rw [max_self] at hh
    refine (Selects.branch (v := 0) (b := 0) hh ?_).weaken le_rfl (by omega)
    split
    · next ht => exact Selects.label (by simpa using ht)
    · next ht => exact Selects.label (by simpa using ht)

def joins (q : Reader A (Key m (Channel p) Unit)) (S : Y.Stamps) :=
  Flow.collect (check q S)

theorem joined (hq : Supplies g q x (Board.place C R v u).read w h) (S : Y.Stamps) :
    Selects g (joins q S) x (Oriented S C (R*v)) (m*joinWork w) (peak h) := by
  have hh := Selects.collect (v := fun _ => joinWork w) (checked hq S)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  exact hh.weaken (Nat.mul_le_mul_right _ (Y.cover.bound.trans (Charge.count_le _))) le_rfl

end Rank2.Forest.Draft
