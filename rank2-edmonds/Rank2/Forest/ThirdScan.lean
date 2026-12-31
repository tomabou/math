import Rank2.Forest.Lookout

/-! Testing one exterior table, with a single call to the discrepancy
routine even if many of its exterior entries are nonzero. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Sight
open Internal Circuit Space

variable {m p d w h t : ℕ} {K I : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m} {j : Y.forest.Chosen}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A Y}
    {z : Bank A (Line m) I} {a : Bank A (Line m) Unit}

def RayCheck (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K)
    (j : Y.forest.Chosen) : Option (Ray m p) → Prop
  | none => Y.forest.exteriorTable C (R*v) j = 0
  | some d => d.Valid Y.forest.active (Y.forest.set j) C R v u

def recordRay (s : Sight A Y) (j : Y.forest.Chosen) (i k : Line m) :
    Select A (Option (Ray m p)) :=
  (s.twice (Y.forest.inPivot j) i k).bind fun n =>
    .label (some ⟨Y.forest.inPivot j,i,false,n.2.outer false (Y.forest.set j)⟩)

theorem Ready.recorded {i k : Line m} (hs : s.Ready g x C R v u w h)
    (hi : Y.forest.set j i.1 = true) (hk : Y.forest.set j k.1 = false)
    (he : residual (R*v) (Y.forest.inPivot j) (C*Y.forest.Q C (R*v)) i k ≠ 0) :
    Selects g (s.recordRay j i k) x (RayCheck C R v u j) (work m w) (peak h) := by
  have ht : (detector (R*v) (Y.forest.inPivot j) i*C*Y.forest.Q C (R*v)) () k ≠ 0 := by
    rw [Matrix.mul_assoc,detector_apply]
    exact he
  refine (hs.twice ht).map ?_
  intro n hn
  have hd : n.1 ≠ j.val := by
    intro hh
    have hh' := hn.1
    rw [hh,hk] at hh'
    contradiction
  exact ⟨(hs.prepared.valid.input j).1,hi,
    Memo.outer_ok (t := false) hn.2 (Y.cover.apart _ _ hd)⟩

variable [Fintype I] {order : I → ℕ}

def searchRay (s : Sight A Y) (j : Y.forest.Chosen) (e : I → Line m) (order : I → ℕ)
    (a : Bank A (Line m) Unit) (z : Bank A (Line m) I) :
    Select A (Option (Ray m p)) :=
  (examineGrid (columnKey ∘ coord) order (lookout (Y.forest.set j) (Y.forest.inPivot j) e a z)).bind fun
    | none => .label none
    | some r => s.recordRay j (coord r.1) (e r.2)

def thirdCost (m w d n k : ℕ) := n*2*k*(4*d+7) + work m w

theorem Ready.rays (hs : s.Ready g x C R v u w h)
    (ha : Delivers g a x (R*v) d t)
    (hz : Restricted g z x (C*Y.forest.Q C (R*v)) (Y.forest.set j) e d t)
    (he : (cut (Space.block (Y.forest.set j)) (Y.forest.crossTable C (R*v) j)).submatrix id e = 0 →
      Y.forest.exteriorTable C (R*v) j = 0) :
    Selects g (s.searchRay j e order a z) x (RayCheck C R v u j)
      (thirdCost m w d (count (Y.forest.set j)) (Fintype.card I))
      (max (4*t+7) (peak h)) := by
  have hp := examined_grid (columnKey ∘ coord) order (c := lookout (Y.forest.set j) (Y.forest.inPivot j) e a z)
    (f := Look (Y.forest.set j) (Y.forest.inPivot j) e (R*v) (C*Y.forest.Q C (R*v)))
    (hz.look ha (hs.prepared.valid.input j).1)
  rw [Fintype.card_prod,coord_size,show 4*d+3+4 = 4*d+7 by omega] at hp
  unfold searchRay thirdCost
  refine hp.bind ?_
  rintro (_|r) hr
  · exact Selects.label (he (look_clear hr))
  · obtain ⟨hk,hn⟩ := look_hit hr
    exact hs.recorded (i := coord r.1) (k := e r.2) r.1.1.property hk hn

end Rank2.Forest.Sight
