import NR53.PopulationCost

/-! At a selected compression site a binding minor has one ordinary
axis and the private axis of its own column pair. The ordinary axis
is found once by scanning only the ordinary prefix. -/
set_option autoImplicit false
namespace NR53
open Finset Locations Forest

def Forest.Graph.tap (g : Graph) (b : ℕ) :=
  tab 0 g.1 (fun k => largest (fun i => decide (g.2.1 i = k)) (fun _ => 0) b)

namespace Bundle
variable {F : Type} [Field F] [DecidableEq F] (x : Bundle F)
abbrev v := count x.2.2+1
abbrev e := x.2.2.1
abbrev b := x.r+x.h
def net := graph x.m x.2.2
def nozzle := x.net.tap x.b
def picked := x.net.pick x.m x.b x.e
def event (k i : ℕ) : Bool :=
  if i < x.e then x.net.2.2.1 k i else
    decide (x.net.2.1 (x.nozzle k) = k) &&
    decide (x.net.2.1 (x.b+(i-x.e)) = k) &&
    !(decide (x.2.1 (x.nozzle k) (2*(x.p+(i-x.e))) = 0))
def delay (k i : ℕ) : ℕ :=
  if i < x.e then x.2.2.2.2.2 i else
    ((0-x.2.2.2.1 (x.nozzle k)-x.2.2.2.1 (x.b+(i-x.e)))/2).toNat
def stopAt := tab 0 x.v (fun k =>
  largest (x.event k) (fun i => 0-(x.delay k i:ℤ)) (x.e+x.h))
def widths := tab 0 x.v (fun k =>
  if x.picked k then x.delay k (x.stopAt k) else 0)
def vector (k : Fin x.v) := x.widths k.val

omit [Field F] [DecidableEq F] in
theorem nozzle_lt (pos : 0 < x.b) (k : Fin x.v) :
    x.nozzle k.val < x.b := by
  have q := largest_bound (fun i => decide (x.net.2.1 i = k.val)) (fun _ => 0) x.b
  rw [nozzle,Graph.tap,tab_in _ _ (show k.val < x.net.1 from k.isLt)]
  omega

def head (pos : 0 < x.b) (k : Fin x.v) : Fin x.m :=
  ⟨x.nozzle k.val,lt_of_lt_of_le (x.nozzle_lt pos k) (Nat.le_add_right _ _)⟩

variable {G : Locations x.m x.e x.v} (d : Describes x.m x.2.2 G)
  {k : Fin x.v} {j : Fin x.h} {y : Fin x.m}
include d

omit [DecidableEq F] in
theorem head_eq (pos : 0 < x.b) (a : Neat x.a) (hk : k ∈ Cleared.pick G (tailSet x.b x.h))
    (u : G.site y = k) (z : G.site (Fin.natAdd x.b j) = k)
    (nz : x.a y (Fin.natAdd x.p j,false) ≠ 0) : x.head pos k = y := by
  have l : y.val < x.b := by
    by_contra! h
    obtain ⟨i,rfl⟩ := tail_iff.mp ((tail_val y).mpr h)
    exact nz (a.blank _ _)
  have s : x.net.2.1 y.val = k.val := (d.seat y).symm.trans (congrArg Fin.val u)
  have t := (largest_spec (fun i => decide (x.net.2.1 i = k.val)) (fun _ => 0) x.b
    _ l (decide_eq_true s)).1
  have h : G.site (x.head pos k) = k := by
    apply Fin.ext
    rw [d.seat]
    change x.net.2.1 (x.nozzle k.val) = k.val
    rw [nozzle,Graph.tap,tab_in _ _ (show k.val < x.net.1 from k.isLt)]
    exact of_decide_eq_true t
  have r := (Cleared.only_two hk u z (i := Fin.natAdd x.p j) (A := x.a)
    (by rwa [a.required_minor])).1
  have m : x.head pos k ∈ piece G.site k univ := mem_piece.mpr ⟨mem_univ _,h⟩
  rw [r,mem_insert,mem_singleton] at m
  refine m.resolve_right (fun eq => ?_)
  have e : x.nozzle k.val = x.b+j.val := congrArg Fin.val eq
  have := x.nozzle_lt pos k; omega

theorem event_private (pos : 0 < x.b) (k : Fin x.v) (j : Fin x.h) :
    x.event k.val (x.e+j.val) ↔
      G.site (x.head pos k) = k ∧ G.site (Fin.natAdd x.b j) = k ∧
      x.a (x.head pos k) (Fin.natAdd x.p j,false) ≠ 0 := by
  rw [event,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  rw [← Fin.val_inj (a := G.site (x.head pos k)),d.seat,
    ← Fin.val_inj (a := G.site (Fin.natAdd x.b j)),d.seat]
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq,decide_eq_false_iff_not,
    and_assoc]
  rfl

end Bundle
end NR53
