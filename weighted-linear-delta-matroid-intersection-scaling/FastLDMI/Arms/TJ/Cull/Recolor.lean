import FastLDMI.Arms.TJ.Cull.Commit

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Cull

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {A L J U R Z : Finset I} {φ ψ ξ : I → I} {C : Board I K}
    {M : I → Symbol I K} {ρ η τ : I → K} {i j k b : I}
    {P Q : Script I K} {S : List (Script I K)} {T : List (I × I)}
    {l r t : List (Label I K)} {o : Order I} {n : ℕ}

variable [DecidableEq K] {X Y : Symbol I K}
  {s t w G H : Finset I} {a c d : I} {m : ℕ} {α : K}
  {l₀ l₁ : Trail I K} {ar : Term I K}
def zone (A L : Finset I) (φ : I → I) (J w : Finset I) :=
  (roots A φ ∩ w) ∪ (L \ J)

theorem zone_sub (n : A ⊆ J) : zone A L φ J w ⊆ live A L φ :=
  union_subset_union inter_subset_left (sdiff_subset_sdiff Subset.rfl n)

theorem only_root {N : I → Col I K} (p : Paint N A L φ)
    (u : Root N A J φ w k) (d : J ⊆ L) (n : A ⊆ J) :
    k ∈ zone A L φ J w ∧
    (∀ i ∈ live A J (repaint φ w k), i ∈ zone A L φ J w → i = k) ∧
    Route A L φ J (repaint φ w k) := by
  have m := p.trim d n
  have y := u.is_root m
  have l := m.recolor u
  have z := repaint_roots m u
  refine ⟨mem_union_left _ (mem_inter.mpr ⟨y,u.mem⟩),?_,p.fixed,?_,l.fixed,?_⟩
  · intro i h b
    rw [live,z,mem_union,mem_insert,mem_sdiff,mem_sdiff] at h
    rw [zone,mem_union,mem_inter,mem_sdiff] at b
    rcases h with (f|⟨v,t⟩)|⟨v,t⟩
    · exact f
    · exact b.elim (fun f => (t f.2).elim)
        (fun f => (f.2 (n (mem_roots.mp v).1)).elim)
    exact b.elim (fun f => (t (mem_roots.mp f.1).1).elim)
      (fun f => (f.2 v).elim)
  · rw [live,z]
    exact union_subset_union (insert_subset y sdiff_subset)
      (sdiff_subset_sdiff d Subset.rfl)
  intro i h
  simp only [repaint,u.closed i h,(mem_roots.mp (p.fixed _ h)).2]

theorem range_ok (n : A ⊆ J) (x : a ∈ s) (y : b ∈ t) (u : s ⊆ A) (v : t ⊆ A) :
    a ∉ range A φ s t w L J ∧ b ∉ range A φ s t w L J ∧
      range A φ s t w L J ⊆ zone A L φ J w := by
  refine ⟨?_,?_,union_subset_union sdiff_subset Subset.rfl⟩
  · intro h
    exact (mem_union.mp h).elim (fun z => (mem_fresh.mp z).2.2.1 x)
      (fun z => (mem_sdiff.mp z).2 (n (u x)))
  intro h
  exact (mem_union.mp h).elim (fun z => (mem_fresh.mp z).2.2.2 y)
    (fun z => (mem_sdiff.mp z).2 (n (v y)))

end Cull

end
end FastLDMI.Arms.TJ
