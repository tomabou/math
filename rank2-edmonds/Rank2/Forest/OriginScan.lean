import Rank2.Forest.Sight
import Rank2.Forest.Projected

/-! First table. Its panel may be the full set of columns at a
dense boundary or the current pivot set inside a guarded epoch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Sight
open Internal Circuit Space

variable {m p w h d t : ℕ} {K I J : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {C : Mid m K} {R : EntryTable m p K}
    {v u : Probe p K} {e : I → Line m} {F : Matrix J (Line m) K}
    {A : Wire} {g : Gauge K} {x : A K} {s : Sight A Y}
    {z : Bank A J I} {f : Bank A J (Line m)}

def origin (s : Sight A Y) (f : Bank A J (Line m)) (i : J) (j : Line m) :
    Select A (Option (J × Badge m p)) :=
  (s.ask (fun _ => f i) j).bind fun n => .label (some (i,n.2.badge false))

def Primary (Y : Memory m p) (C : Mid m K) (R : EntryTable m p K) (v u : Probe p K)
    (F : Matrix J (Line m) K) : Option (J × Badge m p) → Prop
  | none => F*Y.forest.Q C (R*v) = 0
  | some t => t.2.Valid Y.forest.active (Board.place C R v u) (pickRow F t.1)

theorem Ready.from_entry (hs : s.Ready g x C R v u w h)
    (hf : Delivers g f x F w h)
    {i : J} {j : Line m} (he : (F*Y.forest.Q C (R*v)) i j ≠ 0) :
    Selects g (s.origin f i j) x (Primary Y C R v u F)
      (work m w) (peak h) := by
  have hr : Delivers g (fun _ : Unit => f i) x (pickRow F i) (4*w+3) (4*h+7) :=
    fun _ k => (hf i k).weaken (by omega) (by omega)
  have hn : (pickRow F i * Y.forest.Q C (R*v)) () j ≠ 0 := by
    rw [← pickRow_mul]
    exact he
  exact (hs.asked hr hn).map fun n hn => Memo.badge_ok (t := false) hn.2

variable [Fintype I] [Fintype J] [Online.Address J]

def search (s : Sight A Y) (f : Bank A J (Line m)) (e : I → Line m)
    (z : Bank A J I) : Select A (Option (J × Badge m p)) :=
  (examineGrid Online.Address.key (columnKey ∘ e) (fun r : J × I => z r.1 r.2)).bind fun
    | none => .label none
    | some r => s.origin f r.1 (e r.2)

def firstCost (m w d n k : ℕ) := n*k*(d+4) + work m w

theorem Ready.searched (hs : s.Ready g x C R v u w h)
    (hf : Delivers g f x F w h)
    (hz : Delivers g z x ((F * Y.forest.Q C (R*v)).submatrix id e) d t)
    (he : (F*Y.forest.Q C (R*v)).submatrix id e = 0 → F*Y.forest.Q C (R*v) = 0) :
    Selects g (s.search f e z) x (Primary Y C R v u F)
      (firstCost m w d (Fintype.card J) (Fintype.card I)) (max t (peak h)) := by
  have hp := examined_grid Online.Address.key (columnKey ∘ e) (c := fun r : J × I => z r.1 r.2)
    (f := fun r => (F * Y.forest.Q C (R*v)) r.1 (e r.2)) (fun r => hz r.1 r.2)
  rw [Fintype.card_prod] at hp
  unfold search firstCost
  refine hp.bind ?_
  rintro (_|r) hr
  · exact Selects.label (he (Matrix.ext fun i j => hr (i,j)))
  · exact hs.from_entry hf hr

end Rank2.Forest.Sight
