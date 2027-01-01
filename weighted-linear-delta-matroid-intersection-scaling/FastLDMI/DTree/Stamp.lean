import FastLDMI.DTree.Responsive

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

open Tier Arbor Tier.Traverse Tier.Stream Polar.Frontier
variable {W : Type} [Fintype W] [DecidableEq W]
    {ρ : W → V} {o h : W} {x y : Traverse.State V K} {s : Traverse.Entry V K}
    {k t m : ℕ} {σ : V ≃ Fin m} {J : Jobs V K k} {policy : Policy}
    {z : Route.Locus policy J}

/-! # Leaf patterns and preservation of the previous free positions -/

variable {d : t ≤ k} {G : W → I} {α : Fin k} {b : Answer W K}
    {D : Finset W} {hold : Prop}

def Stamp (x : Traverse.State V K) (ρ : W → V) (D : Finset W) :=
  ∀ i, ∃ j, x.m j = x.m (ρ i) ∧
    ∀ k, x.m (ρ k) = x.m (ρ i) → (k ∈ D ↔ ρ k ∈ pattern j (x.m (ρ i)))

omit [Fintype W] [DecidableEq W] in
theorem Stamp.empty (z : Route.Locus policy J) (ρ : W → V) : Stamp (z.stage 0) ρ ∅ := by
  intro i
  exact ⟨(z.stage 0).m (ρ i),z.fixed 0 _,fun _ _ => by simp [pattern]⟩

omit [Field K] [Fintype V] [Fintype W] in
theorem Stamp.of_pattern (p : Slice x ρ h) (i : W) : Stamp x ρ (pattern i h) := by
  intro j
  refine ⟨ρ i,(show x.m (ρ i) = ρ h from p.span.mem i).trans (p.span.mem j).symm,?_⟩
  intro k _
  simp [show x.m (ρ j) = ρ h from p.span.mem j,pattern,mem_symmDiff,p.span.inj.eq_iff]

omit [Field K] [Fintype V] [Fintype I] in
theorem Stamp.join (r : ∀ i j, x.m (ρ i) = x.m (ρ j) → G i = G j)
    (s : ∀ i, Stamp x (below ρ G i) (cut G i D)) : Stamp x ρ D := by
  intro i
  obtain ⟨j,e,u⟩ := s (G i) ⟨i,rfl⟩
  exact ⟨j,e,fun k v => (mem_cut G (x:=⟨k,r _ _ v⟩)).symm.trans (u ⟨k,r _ _ v⟩ v)⟩

theorem owner_outside (u : Route.Step policy x s y) (n : i ∉ s.item.scope) :
    x.bank.owner i = y.bank.owner i := by
  have q := mt (u.scope _).mpr n
  cases u with | openAt => exact if_neg q

theorem owner_free (u : Route.Step policy x s y) (d : i ∈ s.item.scope)
    (n : y.bank.owner i = none) : s.frame = none ∧ x.bank.owner i = none := by
  have q := (u.scope _).mp d
  cases u with
  | openAt w =>
    cases w.disk with
    | ordinary => exact ⟨rfl,(if_pos q).trans n⟩
    | packet _ m => have := n.symm.trans (m i q); contradiction

structure Claim (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k) (ρ : W → V)
    (h : W) (hold : Prop) (b : Answer W K) : Prop where
  raised : Raised z σ d ρ h b
  stamp : Stamp (z.stage 0) ρ b.chosen
  fixed : hold → ∀ i, (z.stage t).bank.owner (ρ i) = none → i ∉ b.chosen
  informs : Informs z σ t (b.chosen.image ρ)

theorem Claim.skip (p : Slice (z.stage (α.val+1)) ρ h)
    (n : ρ h ≠ (J α).item.hub) (u : Claim z σ α.isLt.le ρ h hold b) :
    Claim z σ α.isLt ρ h hold b :=
  ⟨u.raised.skip p n,u.stamp,fun r i e =>
    u.fixed r i ((owner_outside (z.step α) (p.away (z.step α) n i)).trans e),u.informs.skip p n⟩

theorem Claim.zero (p : Slice (z.stage t) ρ h) (σ : V ≃ Fin m) (d : t ≤ k)
    (e : portion volume J t ρ = 0) (hold : Prop) :
    Claim z σ d ρ h hold ⟨∅,Star.unitVec K h⟩ :=
  ⟨empty_default (vacant p σ d e).faced h,Stamp.empty z ρ,(fun _ _ _ => notMem_empty _),by simp [Informs]⟩

theorem coarsens (z : Route.Locus policy J) (d : t ≤ k) (i j : V)
    (u : (z.stage 0).m i = (z.stage 0).m j) : (z.stage t).m i = (z.stage t).m j := by
  induction t with
  | zero => exact u
  | succ t ih => exact (z.step ⟨t,d⟩).finer (ih (Nat.le_of_succ_le d))

end
end FastLDMI.DTree
