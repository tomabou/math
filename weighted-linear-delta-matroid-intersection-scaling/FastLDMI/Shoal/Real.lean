import FastLDMI.Shoal.Panel

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}

open TF
variable {m : V → V} {n : ℕ} {F : Book V K n} {j₀ : Fin n → V}

open Dag Stop
variable {I : Type} [Fintype I] [LinearOrder I] {v : I → V → K} {d₀ : I → Finset V}
    {M L₀ N₀ : List (Band I V K)} {e e' : Stop V n} {a a' w : Finset I}
    {C : Board I K} {X₀ : Band I V K} {i₀ j₁ : I}

namespace Panel
variable (u₀ : Panel h q B A p H l r M t m F j₀ v d₀)
include u₀


theorem unpack (k : Won h B A g s) (w : ¬Disjoint s H) :
    ∃ i u E, Trial h t l i u ∧ Tape q B (sites M) (s \ (H ∪ t)) E ∧
      s ∩ (H ∪ t) = {p,i} ∪ u ∧
      value A.normal g E (unitVec K p) (axis B i u) ≠ 0 := by
  obtain ⟨i,r,m⟩ := not_disjoint_iff.mp w
  have v := mem_union_left t m
  have z := u₀.plan
  obtain ⟨w',E,e⟩ := pull z.route.lane z.calm k.1
    (not_disjoint_iff.mpr ⟨_,r,v⟩)
  obtain ⟨j,u,n,l⟩ := Trial.extract z w'
    (not_disjoint_iff.mpr ⟨_,mem_inter.mpr ⟨r,v⟩,m⟩)
  obtain ⟨x,y⟩ := Trial.ok z n
  refine ⟨j,u,E,n,e,l,(readout z.route.lane e z.calm x y).mp ?_⟩
  rw [←l,sdiff_union_inter]
  exact k.2

theorem fail (c : ∀ e : Stop V n, ok l e → ∀ a, ¬Passes B A p M F v g e a) :
    Coast.Later h B A g (H ∪ t) := by
  apply close u₀.plan
  intro s r m e
  obtain ⟨i,u,E,r,h₁,_,a⟩ := u₀.unpack ⟨r,e⟩ m
  obtain ⟨x,y⟩ := value_right A.normal g E (unitVec K p)
  rw [y] at a
  obtain ⟨e',z,j,_⟩ := Stop.covers u₀.plan u₀.book r a
  rw [←y] at j
  obtain ⟨b,F,l,k,_⟩ := (Virtual.empty M).expand u₀.ready u₀.aligned
    u₀.plan.route.lane.march h₁ (by simp [gather]) j
  exact c e' z b ⟨_,l,k⟩

end Panel


end
end FastLDMI.Shoal
