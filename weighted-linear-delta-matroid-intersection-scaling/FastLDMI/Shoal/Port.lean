import FastLDMI.Coast.Ready

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Shoal
open Arms Polar Port Gale Coast Star
open Arms.Portal
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d H : Finset V}
    {f g a b x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R N : List (Site V K)} {p : V}

variable {l r : List V} {D E : List (Slot V K)}


theorem contact (l : Journey h B s P t) (e : i ∈ t)
    (v : ∀ X ∈ P, B X.pivot i = 0) (m : ∀ j ∈ t, B j i = 0) :
    ∀ j ∈ s, B j i = 0 := by
  induction l with
  | nil => exact m
  | cons _ a c b ih =>
    rw [a]
    intro j n
    rcases mem_union.mp n with z|z
    · rw [c.entries _ z _ (b.sub e),v _ (.head _),mul_zero]
    exact ih e (fun _ k => v _ (.tail _ k)) m _ z

theorem any_arm (w : Fielding h q B H p l r) (j : V) :
    ∃ i ∈ H, i ≠ p ∧ i ≠ j := by
  have z : 1 < l.toFinset.card := by
    rw [List.toFinset_card_of_nodup (List.nodup_cons.mp w.row.long).2]
    exact w.multiple
  obtain ⟨a,b,c,d,e⟩ := one_lt_card.mp z
  have g := (w.mem _).mp (List.mem_toFinset.mp b)
  have u := (w.mem _).mp (List.mem_toFinset.mp d)
  by_cases y : a = j
  · subst j;exact ⟨c,u.1,u.2,Ne.symm e⟩
  exact ⟨a,g.1,g.2,y⟩

/-- A vanishing port would make the hub a zero column, contradicting a
two-probe test with one of the nonpivot arm labels. -/
theorem port (z : Plan h q B A p H l r P t) (g : V → K) :
    ((start A.normal g).process q B P).F (unitVec K p) ≠ 0 := by
  intro e
  have n : p ∈ H ∪ t := mem_union_left _ z.tail.pivot
  obtain ⟨u,v⟩ := z.route.lane.incoming z.calm z.active ⟨_,n⟩ e
  simp only [dot_unit] at u v
  have w := contact z.route.lane.journey n v
    (fun j m => by rw [z.calm.alt.skew,z.tail.quiet _ m,neg_zero])
  obtain ⟨i,k,b,y⟩ := any_arm z.fielding A.pivot
  have j := z.key _ k
  have h₁ : ¬ A.off (unitVec K i) := by
    intro o;have r := o _ j;simp [y] at r
  obtain ⟨s,m,d,a⟩ := z.active.power _ h₁
  have h₂ : i ∈ s := by
    by_contra c
    have f : sees h B s A.normal (unitVec K i) := ⟨_,Subset.rfl,d,a⟩
    exact f.flip.nonzero fun j n => unit_supp i (mem_singleton_self _) j
      (fun y => c ((mem_singleton.mp y) ▸ n))
  have h₃ : p ∈ s := (z.tail.fiber i).mp k ▸ (d _ h₂).1
  have c : Null B s (unitVec K p) :=
    ⟨unit_supp _ h₃,fun j o => by change B j ⬝ᵥ _ = _;rw [dot_unit,w _ (m o)]⟩
  have e := tested a _ c (by rw [dot_unit,u]) (by simp [b])
  simpa using congrFun e p


end
end FastLDMI.Shoal
