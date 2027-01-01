import FastLDMI.Tier.Rewrite.Protected

/-! # Every opening contains an even number of selected physical positions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

open Traverse Replay MM MM.Schur
variable {m k j₀ : ℕ} {e : V ≃ Fin m} {r : Axis V}
  {F : Stream.Jobs V K k} {α : Fin k} {T : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Rect K k m} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {d : j₀ ≤ k}

variable {θ : V → V} {u₀ : Store V K}


theorem hub_mem {x : Traverse.State V K} (p : Choice x D θ)
    (t : x.m i = i) (n : x.nodes i ≠ .point) (w : x.m j = i) (a : j ∈ D) : i ∈ D := by
  cases k : x.nodes i with
  | point => exact (n k).elim
  | pair L J => exact (p.leaf i L J t k j w).mp a
  | fork =>
    have u := p.hub i t (by rw [k]; trivial)
    rw [u j w,pattern,mem_symmDiff,mem_singleton,mem_singleton] at a
    rw [u i t,pattern,mem_symmDiff,mem_singleton,mem_singleton]
    exact Or.inr ⟨rfl,fun e => a.elim (fun z => z.2 (z.1.trans e.symm)) (fun z => z.2 (z.1.trans e))⟩

theorem pattern_card {x : Traverse.State V K} (e : V ≃ Fin m)
    (t : x.m i = i) (c : x.m j = i)
    (d : ∀ l, x.m l = i → (l ∈ pull e T ↔ l ∈ pattern j i)) :
    (sliceOf (x.m ∘ e.symm) i T).card % 2 = 0 := by
  have g : sliceOf (x.m ∘ e.symm) i T = pattern (e j) (e i) := by
    ext y
    obtain ⟨l,rfl⟩ := e.surjective y
    rw [slice_mem,Function.comp_apply,Equiv.symm_apply_apply,← mem_pull]
    by_cases a : x.m l = i
    · simp [d l a,a,pattern,mem_symmDiff,e.injective.eq_iff]
    have p : l ≠ i := fun y => a (y ▸ t)
    have b : l ≠ j := fun y => a (y ▸ c)
    simp [a,pattern,mem_symmDiff,e.injective.eq_iff,p,b]
  rw [g]; exact pattern_even ..

theorem balanced (z : Route.Locus policy F) (e : V ≃ Fin m)
    (a : Choice (z.stage 0) (pull e T) θ) : Route.Balanced e F T := by
  intro α
  rw [←decompose_card (z.group e 0)]
  apply Nat.mod_eq_zero_of_dvd
  apply Finset.dvd_sum
  intro i _
  apply Nat.dvd_of_mod_eq_zero
  by_cases g : (sliceOf (z.group e 0) i (within (Trial.region e (F α)) T)).Nonempty
  · obtain ⟨j,r⟩ := g
    obtain ⟨u,b⟩ := (slice_mem ..).mp r
    obtain ⟨n,w⟩ := (mem_within ..).mp u
    have c : (z.stage 0).m (e.symm j) = i := b
    have t : (z.stage 0).m i = i := by rw [←c,z.fixed]
    have p : (z.stage 0).nodes i ≠ .point := by
      intro m
      have y : e.symm j ∈ (F α).item.scope ↔ i ∈ (F α).item.scope := by
        have v : z.group e 0 j = z.group e 0 (e i) := by rw [encoded,t,b]
        simpa [Trial.region] using z.closed (α:=α) v (Nat.zero_le α.val)
      exact point_out (z:=z) (i:=i) ⟨t,m⟩ e α (y.mp w)
    obtain ⟨_,_,q⟩ := z.valid 0
    have d : e.symm j ∈ pull e T := by simp [n]
    obtain ⟨l,g,v⟩ := choice_pattern q a t p (hub_mem a t p c d)
    have u₀ : Sectional.Closed (z.group e 0) (Trial.region e (F α)) :=
      fun _ _ n => z.closed n (Nat.zero_le α.val)
    rcases slice_closed u₀ T i with k|k
    · simp [k]
    rw [k]
    exact pattern_card e t g v
  simp [Finset.not_nonempty_iff_eq_empty.mp g]

end
end FastLDMI.Tier.Rewrite
