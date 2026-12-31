import Rank2.Forest.Tentative
import Rank2.Forest.Retain

/-!
# A node of the variation search
The varying axes and two reserved sites per obligation determine the
entire support of the node. All obligations travel with the child
where the scalar discrepancy survives.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Secant
open Internal Circuit Duo Component Micro

structure Node (m : ℕ) (I : Type) where
  axes : Support m
  edge : I → Link m

structure Signal (m : ℕ) where
  i : Fin m
  j : Fin m
  mode : Bool

variable {m n h : ℕ} {I J T K : Type} [Fintype I] [Field K] {g : Gauge K}
    {P Q : Palette m J T K} {c : J} {N : Node m I} {B : Support m}
    {x y : Fin m → K} {L : Capacity} {u : I → Signal m}

def Node.area (N : Node m I) :=
  joint N.axes (areas (fun i => (N.edge i).sites) Finset.univ.toList)

def Node.mass (N : Node m I) := count N.axes + 2*Fintype.card I

def Node.Apart (N : Node m I) := ∀ i, Forest.Apart (N.edge i).sites N.axes

theorem Node.width (N : Node m I) : count N.area ≤ N.mass := by
  have he := areas_bound (fun i => (N.edge i).sites)
    (l := Finset.univ.toList) (fun _ _ => pair_count ..)
  rw [Finset.length_toList,Finset.card_univ] at he
  exact (joint_count ..).trans (Nat.add_le_add_left he _)

theorem Node.ax (N : Node m I) : Inside N.axes N.area := joint_left _ _

theorem Node.inc (N : Node m I) (i : I) : Inside (N.edge i).sites N.area :=
  (area_in (f := fun i => (N.edge i).sites) (j := i)
    (l := Finset.univ.toList) (by simp)).trans (joint_right _ _)

theorem Node.inside (ha : Inside N.axes B) (hb : ∀ i, Inside (N.edge i).sites B) :
    Inside N.area B := by
  refine joint_inside ha ?_
  intro p hp
  obtain ⟨i,_,hi⟩ := areas_iff.mp hp
  exact hb i p hi

structure StableAt (N : Node m I) (c : J) (P : Palette m J T K) : Prop where
  live : Live N.area (probe P c)
  oriented : ∀ i, (N.edge i).tree.Oriented P.C (probe P c)

theorem StableAt.safe (h : StableAt N c P) (i : I) :
    Safe (N.edge i) P.C (probe P c) :=
  ⟨fun _ hj => h.live _ (N.inc i _ hj),h.oriented i⟩

structure Diff (N : Node m I) (c : J)
    (P : Palette m J T K) (x : Fin m → K) (Q : Palette m J T K) (y : Fin m → K) : Prop where
  apart : N.Apart
  left : StableAt N c P
  right : StableAt N c Q
  alignment : Aligned P x Q y
  within : Within N.axes x y
  distinct : ∀ i, Distinct c (N.edge i) P Q

theorem Diff.not_same [Nonempty I] (h : Diff N c P x Q y) : x ≠ y := by
  intro he
  subst y
  have e := h.alignment.unique (Aligned.refl P x)
  subst Q
  exact h.distinct (Classical.arbitrary I) (Similar.refl ..)

theorem Diff.some_axis [Nonempty I] (h : Diff N c P x Q y) : 0 < count N.axes := by
  by_contra! hn
  apply h.not_same
  ext i
  apply h.within
  exact Bool.eq_false_iff.mpr (fun he => (Nat.not_lt.mpr hn) (Seal.pos he))

def Signal.valid (N : Node m I) (i : I) (u : Signal m) :=
  (N.edge i).sites u.i = true ∧ N.axes u.j = true

def Signal.rule (c : J) (u : Signal m) : Test (Key m J T) :=
  .single (outward c c u.i u.j u.mode)

variable [Online.Address I]

def ruleList (c : J) (u : I → Signal m) : List (Test (Key m J T)) :=
  (Online.ordered Finset.univ).flatMap fun i => [Signal.rule c (u i)]

theorem rules_weight (c : J) (u : I → Signal m) :
    weight (ruleList (T := T) c u) ≤ 653*Fintype.card I := by
  unfold ruleList
  refine (weight_bind (n := 653) ?_).trans (by simp)
  intro i _
  rw [Signal.rule,weight_cons,weight_nil,Test.weight_single]
  have he := outward_weight (T := T) (c := c) (d := c) (i := (u i).i) (j := (u i).j) (u i).mode
  omega

theorem rules_clear : Clear P.read (ruleList c u) ↔
    ∀ i, (Signal.rule c (u i)).value P.read ≠ 0 := by
  simp [ruleList,clear_bind]

structure Answer (N : Node m I) (g : Gauge K) (L : Capacity) (c : J)
    (P : Palette m J T K) (x : Fin m → K) (u : I → Signal m) (y : Fin m → K) : Prop where
  correct : ∀ i, Signal.valid N i (u i)
  offer : Offer g L.point P x N.area (ruleList c u) y

end Rank2.Forest.Secant
