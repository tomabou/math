import FastLDMI.Dale.Local

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Dale
open Global.Finder Arms Polar Gale Coast Shoal Crag Reef Ford Weir Arms.TJ
noncomputable section

variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {i j y : V} {g f : V → K} {v : V} {s t a b : Finset V}
    {A X Y : Site V K} {c N k : ℕ} {p : V}
    {C : Context U V K} {P R : List (Site V K)}
    {w₀ : Axis U} {d : Axis V} {r : List V} {q : V → V} {Q : V → ℤ}

variable {x : Input C f q p r Q k}
    {y₀ : Step C.hub C.form s f A t}
    {z : Trek C.hub C.form s f (A::P) b}

variable [DecidableEq K]


def bound (s H : Finset V) (p : V) (r : List V) :=
  1 + 200*(s \ H).card + if p ∈ s then 100*(r.length+1) else 0

def total (d : Axis V) (s : Finset V) (p : V) :=
  1 + 4*s.card + if p ∈ s then 2*(d.len+1) else 0

namespace Input
include x y₀ z

theorem front (d : Axis V) :
    amount (width C p r A) (bound t C.star p r) ≤ bound s C.star p r ∧
    queries (work d C p A) (total d t p) ≤ total d s p := by
  have h := x.bridge (z:=z) (y₀:=y₀)
  have a : s.card = A.zone.card + t.card := by rw [h.union,card_union_of_disjoint h.split.disjoint]
  have u : (s \ C.star).card = (A.zone \ C.star).card + (t \ C.star).card := by
    rw [h.union,union_sdiff_distrib,card_union_of_disjoint (h.split.disjoint.mono
      sdiff_subset sdiff_subset)]
  have v := card_pos.mpr (show A.zone.Nonempty from ⟨_,h.here.mem⟩)
  simp only [width,work,amount,queries,bound,total,a,u]
  by_cases t₀ : (flag C.star p A).val
  · have n := ((flag_ok _ _ _).1.mp t₀).2
    simp only [if_pos t₀,if_pos (h.head n),if_neg (disjoint_left.mp h.split.disjoint n)]
    omega
  have b := h.no (Bool.eq_false_iff.mpr t₀)
  rw [sdiff_eq_self_of_disjoint b]
  simp only [if_neg t₀]
  by_cases q : p ∈ t
  · rw [if_pos q,if_pos q,if_pos (h.tail q),if_pos (h.tail q)]
    omega
  simp only [if_neg q]
  split <;> omega

omit y₀ z
theorem sum (d : Axis V) (a : Trek C.hub C.form s f P b) :
    charge (width C p r) P ≤ bound s C.star p r ∧
    count (work d C p) P ≤ total d s p := by
  induction P generalizing s with
  | nil => simp only [charge,count,total,bound];omega
  | cons A P ih =>
    obtain ⟨t,y,u⟩ := Ford.step a
    have w := ih u
    have h := x.front (y₀:=y) (z:=a) d
    rw [charge,count]
    exact ⟨(Nat.add_le_add_left w.1 _).trans h.1,(Nat.add_le_add_left w.2 _).trans h.2⟩
end Input


end
end FastLDMI.Dale
