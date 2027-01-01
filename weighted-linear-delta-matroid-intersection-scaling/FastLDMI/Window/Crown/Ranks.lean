import FastLDMI.Window.Crown.Split

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open MM Arms.Dag
noncomputable section
namespace Crown
variable {V K : Type} [DecidableEq V]
  {i j h k p : V} {C H J D : Finset V} {m g : V → V} {l z : List V}
  {n u : ℕ} {v : Axis V}

namespace Branch
variable (a : Branch D C m g)
include a

theorem prior_one : sites C m = 1 := by
  obtain ⟨x,p,_⟩ := a.split
  rw [sites_eq]
  suffices C.filter (fun i => m i = i) = {m x} by rw [this,card_singleton]
  ext i
  simp only [mem_filter,mem_singleton]
  constructor
  · rintro ⟨q,t⟩
    exact t.symm.trans ((a.common x p i (a.inside q)).mpr q)
  intro e; subst i
  exact ⟨a.prior x p,(a.common x p _ (a.inside (a.prior x p))).mpr (a.prior x p)⟩

theorem next_many : 2 ≤ sites C g := by
  obtain ⟨x,p,y,q,e⟩ := a.split
  exact Crown.split p q e a.next a.fixed

theorem count : sites D g + 1 = sites D m + sites C g := by
  have h (d : V → V) : sites D d = sites (D \ C) d + sites C d :=
    (sum_sdiff a.inside).symm
  have z : sites (D \ C) g = sites (D \ C) m := sum_congr rfl fun i p =>
    by rw [a.outside i (mem_sdiff.mp p).1 (mem_sdiff.mp p).2]
  rw [h,h m,z,a.prior_one]; omega

theorem strictly : sites D m + 1 ≤ sites D g := by have := a.count; have := a.next_many; omega

theorem spare : Crown.spare D g + 1 ≤ Crown.spare D m := by
  have := a.strictly; have := total D m; have := total D g; omega

end Branch

theorem same_parts (q : ∀ i ∈ C, ∀ j ∈ C, m i = m j ↔ g i = g j) (p : i ∈ C) :
    part C m i = part C g i := by ext; rw [mem,mem];exact and_congr_right fun t => q _ t _ p

theorem Major.relabel (u : Major C m H)
    (q : ∀ i ∈ C, ∀ j ∈ C, m i = m j ↔ g i = g j) : Major C g H := by
  obtain ⟨i,p,t⟩ := u.child
  exact ⟨⟨i,p,(same_parts q p).symm.trans t⟩,fun i p => by rw [← same_parts q p]; exact u.best i p⟩

end Crown

end
end FastLDMI.Gliding
