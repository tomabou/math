import FastLDMI.DTree.Amounts
import FastLDMI.DTree.Node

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

/-! # Invariant of one uncompressed answer -/

variable {d : t ≤ k} {G : W → I} {D : Finset W} {Q : Rep W K}
    {α : Fin k} {a₀ : Heads G} {b : Answer W K}

def Faced (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k) (ρ : W → V)
    (D : Finset W) (Q : Rep W K) :=
  let H := pulled z σ d ρ * graph D 0
  Plane H ∧ Layer H ((z.stage t).q ∘ ρ) (amount z ρ t D) Q

def Raised (z : Route.Locus policy J) (σ : V ≃ Fin m) (d : t ≤ k) (ρ : W → V)
    (h : W) (b : Answer W K) :=
  ∃ Q, Faced z σ d ρ b.chosen Q ∧ Ray h b.ray Q

theorem Faced.skip (p : Slice (z.stage (α.val+1)) ρ h)
    (n : ρ h ≠ (J α).item.hub) (u : Faced z σ α.isLt.le ρ D Q) :
    Faced z σ α.isLt ρ D Q := by
  have e : (z.stage (α.val+1)).q ∘ ρ = (z.stage α).q ∘ ρ := funext fun i =>
    ((z.step α).outside (p.away (z.step α) n i)).2.1.symm
  rw [Faced,pulled_skip p σ n,e,amount_skip p n]
  exact u

theorem Raised.skip (p : Slice (z.stage (α.val+1)) ρ h)
    (n : ρ h ≠ (J α).item.hub) (u : Raised z σ α.isLt.le ρ h b) :
    Raised z σ α.isLt ρ h b := by
  obtain ⟨Q,e,r⟩ := u
  exact ⟨Q,e.skip p n,r⟩

theorem Faced.join {Q : Family G K}
    (grouped : ∀ i j, (z.stage t).m (ρ i) = (z.stage t).m (ρ j) → G i = G j)
    (p : ∀ i, Faced z σ d (below ρ G i) (cut G i D) (Q i)) :
    Faced z σ d ρ D (direct G Q) := by
  let R := fun i => pulled z σ d (below ρ G i)
  let S := fun i => R i * graph (cut G i D) 0
  have q : ∀ i, Plane (S i) := fun i => (p i).1
  have r := Bundle.layers G (P:=S) (Q:=Q) (w:=fun i => amount z (below ρ G i) t (cut G i D))
    (q:=(z.stage t).q ∘ ρ) q (fun i => (p i).2)
  have l : Same (direct G S) (pulled z σ d ρ * graph D 0) := by
    rw [← pulled_weave z σ d grouped]
    exact Bundle.weave_coord G R D
  rw [← amount_split] at r
  exact ⟨l.plane (Bundle.plane q),r.change l (.refl _)⟩

theorem Raised.join {c : Replies G K}
    (grouped : ∀ i j, (z.stage t).m (ρ i) = (z.stage t).m (ρ j) → G i = G j)
    (p : ∀ i, Raised z σ d (below ρ G i) (a₀ i) (c i)) :
    ∃ Q, Faced z σ d ρ (choices c) (direct G Q) ∧ Lines a₀ (signals c) Q := by
  choose Q f q using p
  exact ⟨Q,Faced.join grouped (fun i => by rw [choices,cut_paste]; exact f i),
    fun i => (f i).2.plane,q⟩

theorem Raised.empty (u : Raised z σ d ρ h b)
    (p : Faced z σ d ρ ∅ (graph ∅ 0)) (e : b.chosen = ∅)
    (j : W) (n : b.ray j ≠ 0) : j = h := by
  obtain ⟨Q,k,r⟩ := u
  rw [e] at k
  have a := r.same (k.2.unique p.2)
  have t : Ray h (Star.unitVec K h) (graph ∅ 0) := by
    simpa [pattern] using (Ray.unit (K:=K) h h)
  obtain ⟨x,y⟩ := t.narrow _ a.line
  rw [X,top_put] at y
  by_contra m
  exact n (by rw [y]; simp [Star.unitVec,Pi.single_apply,m])

theorem empty_default (u : Faced z σ d ρ ∅ (graph ∅ 0)) (h : W) :
    Raised z σ d ρ h ⟨∅,Star.unitVec K h⟩ :=
  ⟨_,u,by simpa [pattern] using (Ray.unit (K:=K) h h)⟩

end
end FastLDMI.DTree
