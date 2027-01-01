import FastLDMI.Shoal.Real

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


theorem extends_on (m : ok l e) (p₀ : Virtual B v M a D) (b : More H l (read p F j₀ d₀ e a) s) :
    gather d₀ a ⊆ s \ (H ∪ t) ∧ ¬Disjoint s H ∧
    ∀ i u, Trial h t l i u → s ∩ (H ∪ t) = {p,i} ∪ u →
      side F e ⊆ u ∧ l.idxOf i ≤ l.idxOf (fromArm j₀ e) := by
  have z := u₀.plan
  have k := trial z u₀.book m
  obtain ⟨j,v,w,y⟩ := b.arm (fromArm j₀ e)
    (mem_union_right _ (mem_union_left _ (by simp))) k.arm
  obtain ⟨j₀',j₁'⟩ := (z.fielding.mem j).mp w
  refine ⟨?_,not_disjoint_iff.mpr ⟨_,v,j₀'⟩,?_⟩
  · intro i r
    have h₁ := (mem_sdiff.mp (p₀.available.decoded u₀.ready z.route.lane.march r)).2
    exact mem_sdiff.mpr ⟨b.out i (mem_union_left _ r) (fun n => h₁ (mem_union_left _ n)),h₁⟩
  intro i u a₁ r
  constructor
  · intro i₁ o
    have p' := k.sub o
    have n := disjoint_left.mp z.tail.sep.symm p'
    have d : i₁ ∈ s ∩ (H ∪ t) := mem_inter.mpr
      ⟨b.out _ (mem_union_right _ (mem_union_right _ o)) n,mem_union_right _ p'⟩
    rw [r] at d
    exact (mem_union.mp d).resolve_left fun a =>
      n (z.tail.pair ((z.fielding.mem _).mp a₁.arm).1 a)
  have d : j ∈ s ∩ (H ∪ t) := mem_inter.mpr ⟨v,mem_union_left _ j₀'⟩
  rw [r] at d
  have g : j = i := mem_singleton.mp ((mem_insert.mp ((mem_union.mp d).resolve_right
    (fun n => disjoint_left.mp z.tail.sep j₀' (a₁.sub n)))).resolve_left j₁')
  exact g ▸ y

theorem improve (m : ok l e) (p₀ : Virtual B v M a D) (b : More H l (read p F j₀ d₀ e a) s)
    (k : Won h B A g s) :
    ∃ e', ok l e' ∧ rank l e' ≤ rank l e ∧ ∃ a', Passes B A p M F v g e' a' ∧
      Beats a' a ∧ (e = e' → a = a' → read p F j₀ d₀ e a = s) := by
  obtain ⟨e₁,e₂,e₃⟩ := u₀.extends_on m p₀ b
  obtain ⟨i,u,E,r,h₁,o,y⟩ := u₀.unpack k e₂
  obtain ⟨u₁,u₂⟩ := e₃ _ _ r o
  obtain ⟨x,y'⟩ := value_right A.normal g E (unitVec K p)
  rw [y'] at y
  obtain ⟨e',z,j,c⟩ := Stop.covers u₀.plan u₀.book r y
  rw [←y'] at j
  obtain ⟨a',D',l₁,g',d,q'⟩ := p₀.expand u₀.ready u₀.aligned
    u₀.plan.route.lane.march h₁ e₁ j
  have w := c e m u₁ u₂
  have le : rank l e' ≤ rank l e := le_of_not_gt fun v =>
    v.ne <| congrArg (rank l) (w v.le).1
  refine ⟨_,z,le,a',⟨_,l₁,g'⟩,d,fun f t₁ => ?_⟩
  obtain ⟨_,h₂,h₃⟩ := w (le_of_eq (congrArg _ f))
  rw [read,part,q' t₁,h₂,h₃,←o,sdiff_union_inter]

end Panel


end
end FastLDMI.Shoal
