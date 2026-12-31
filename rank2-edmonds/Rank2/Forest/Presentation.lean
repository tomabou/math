import Rank2.Forest.TransferGuards
import Rank2.Forest.RootAddress
import Rank2.Forest.Simultaneous

/-!
# Simultaneous preservation of forest data
The list has linear total weight even when retained paths are long.
The only dynamic choice is one pivot coordinate per active site.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Duo

variable {α H K : Type} [Field K] {r : H → List (Test α)} {c : H → ℕ}

theorem weight_list (l : List H) (h : ∀ i, weight (r i) ≤ c i) :
    weight (l.flatMap r) ≤ (l.map c).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.flatMap_cons,weight_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h i) ih

variable [Fintype H] [Online.Address H]

def collect (r : H → List (Test α)) := (Online.ordered Finset.univ).flatMap r

theorem collect_weight (h : ∀ i, weight (r i) ≤ c i) :
    weight (collect r) ≤ ∑ i, c i := by
  unfold collect
  let v := Online.ordered (Finset.univ : Finset H)
  have hv : List.Perm v Finset.univ.toList :=
    List.perm_ext_iff_of_nodup (Online.nodup_ordered _) (Finset.nodup_toList _) |>.mpr
      fun _ => by simp [v]
  have hs := weight_list v h
  rw [(hv.map c).sum_eq, Finset.sum_map_toList] at hs
  exact hs

theorem collect_clear {x : α → K} : Clear x (collect r) ↔ ∀ i, Clear x (r i) := by
  simp [collect,clear_bind]

end Rank2.Forest.Circuit

namespace Rank2.Forest.Memory
open Internal Circuit Duo Retry

variable {m p w h : ℕ} {K : Type} [Field K] {Y : Memory m p}
    {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K} {a : Fin m → Fin 2}
    {P : Board m p K}

def guards (Y : Memory m p) (a : Fin m → Fin 2) :=
  collect (fun i => tie (Y.forest.tree i) Board.live a ++ (Y.stamp i).guards)

theorem weight_le (Y : Memory m p) (a : Fin m → Fin 2) :
    weight (Y.guards a) ≤ 24468*m := by
  refine (collect_weight (c := fun i => 24468*count (Y.forest.set i)) ?_).trans ?_
  · intro i
    rw [weight_append]
    have ht := tie_weight (D := Y.forest.tree i) (T := Unit) (a := a)
      (c := Board.live (p := p))
    have := Stamp.size (Y.stamp i)
    omega
  · rw [←Finset.mul_sum]
    exact Nat.mul_le_mul_left _ (total_count_le _ Y.cover.apart)

theorem standing (h : Clear P.read (Y.guards a)) : Standing Y.forest Board.live P := by
  have hk (i) := tie_safe (clear_append.mp (collect_clear.mp h i)).1
  refine ⟨?_,fun i => (hk i).2⟩
  intro j hj
  obtain ⟨i,hi⟩ := Y.cover.cover j hj
  exact (hk i).1 j hi

theorem saved (h : Clear (Board.place C R v u).read (Y.guards a)) :
    Y.Compatible C R v := by
  have ht := standing h
  refine ⟨?_,?_,?_⟩
  · simpa only [Board.current] using ht.live
  · intro i
    simpa only [Board.core,Board.current] using ht.edges i
  intro i
  exact (Stamp.valid_iff _).mp (clear_append.mp (collect_clear.mp h i)).2

theorem maintains (h : Clear P.read (Y.guards a)) :
    Preserve Y.forest Board.live P (Y.guards a) :=
  ⟨Y.cover,standing h,fun _ => standing⟩

theorem Compatible.clear (u : Probe p K) (hc : Y.Compatible C R v)
    (ha : ∀ i, Y.forest.active i = true → a i = pivotIndex (R*v) i) :
    Clear (Board.place C R v u).read (Y.guards a) := by
  apply collect_clear.mpr
  intro i
  refine clear_append.mpr ⟨tie_iff.mpr ⟨?_,?_⟩,(Stamp.valid_iff _).mpr (hc.kept i)⟩
  · intro j hj
    have h := Y.cover.inside _ _ hj
    rw [ha _ h]
    exact pivot_ne (hc.live _ h)
  · simpa only [Board.core,Board.current] using
      (show (Y.forest.tree i).Oriented C (R*v) from hc.edges i)

variable [DecidableEq K] {A : Wire} {g : Gauge K} {x : A K}
    {q : Reader A (Key m (Channel p) Unit)}

def selectPins (Y : Memory m p) (q : Reader A (Key m (Channel p) Unit)) :=
  anchors Y.forest.active Board.live q

theorem selectPins_ok (hc : Y.Compatible C R v)
    (hq : Supplies g q x (Board.place C R v u).read w h) :
    Selects g (Y.selectPins q) x
      (fun a => Clear (Board.place C R v u).read (Y.guards a)) (m*(w+2)) h := by
  refine ((anchors_ok Y.forest.active Board.live hq).change ?_).weaken
    (Nat.mul_le_mul_right _ (Charge.count_le _)) le_rfl
  intro a ha
  exact hc.clear u (by simpa only [Board.current] using ha)

end Rank2.Forest.Memory
