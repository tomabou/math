import FastLDMI.DTree.Vacant
import FastLDMI.Tier.Sectional.Subchange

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

/-! # Local response condition at every opened branch

The concrete indexing (including the order) of an answering call
is retained existentially in the correctness predicate.  The set of
exposed leaves in this predicate is always on the original names.
-/

variable {D E : Finset V} {α β : Fin k} {d : Finset W}

def Responsive (z : Route.Locus policy J) (σ : V ≃ Fin m) (β : Fin k) (D : Finset V) :=
  ∃ (W : Type) (_f : Fintype W) (_g : DecidableEq W) (ρ : W → V) (Q : Rep W K),
    Span (fun i => i ∈ (J β).item.scope) ρ ∧
    Faced z σ β.isLt ρ (Sectional.pull ρ D) Q ∧ ¬Same Q (graph ∅ 0)

def Informs (z : Route.Locus policy J) (σ : V ≃ Fin m) (t : ℕ) (D : Finset V) :=
  ∀ β : Fin k, β.val < t → ∀ i ∈ D, i ∈ (J β).item.scope →
    (z.stage (β.val+1)).bank.owner i = none → Responsive z σ β D

theorem Responsive.transfer (u : Responsive z σ β D)
    (p : ∀ i ∈ (J β).item.scope, i ∈ D ↔ i ∈ E) : Responsive z σ β E := by
  obtain ⟨W,f,g,ρ,Q,a,b,t⟩ := u
  have e : Sectional.pull ρ D = Sectional.pull ρ E := by
    ext i; rw [Sectional.mem_pull,Sectional.mem_pull]; exact p _ (a.mem i)
  exact ⟨W,f,g,ρ,Q,a,e ▸ b,t⟩

theorem Informs.transfer (u : Informs z σ t D)
    (p : ∀ β : Fin k, β.val < t → ∀ i ∈ (J β).item.scope, i ∈ D ↔ i ∈ E) :
    Informs z σ t E := fun β h i d m n =>
  (u β h i ((p β h i m).mpr d) m n).transfer (p β h)

omit [Fintype W] [DecidableEq W] in
theorem Informs.skip (p : Slice (z.stage (α.val+1)) ρ h)
    (n : ρ h ≠ (J α).item.hub) (u : Informs z σ α (d.image ρ)) :
    Informs z σ (α.val+1) (d.image ρ) := by
  intro β b i e m q
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ b) with r|r
  · have y : β = α := Fin.ext r
    subst β
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    exact (p.away (z.step α) n i m).elim
  exact u β r i e m q

theorem scope_same (z : Route.Locus policy J) (p : t ≤ k) (b : β.val < t)
    (i j : V) (q : i ∈ (J β).item.scope) (v : j ∈ (J β).item.scope) :
    (z.stage t).m i = (z.stage t).m j := by
  induction t,b using Nat.le_induction with
  | base => exact (((z.step β).scope i).mp q).trans (((z.step β).scope j).mp v).symm
  | succ n _ ih => exact (z.step ⟨n,p⟩).finer (ih (Nat.le_of_succ_le p))

omit [Fintype I] in
theorem Informs.join {G : W → I} (p : t ≤ k)
    (r : ∀ i j, (z.stage t).m (ρ i) = (z.stage t).m (ρ j) → G i = G j)
    (u : ∀ i, Informs z σ t ((cut G i d).image (below ρ G i))) :
    Informs z σ t (d.image ρ) := by
  intro β h i a m n
  obtain ⟨i,a,rfl⟩ := mem_image.mp a
  have e (j : V) (w : j ∈ (J β).item.scope) :
      j ∈ (cut G (G i) d).image (below ρ G (G i)) ↔ j ∈ d.image ρ := by
    constructor
    · rintro l
      obtain ⟨b,v,e⟩ := mem_image.mp l
      exact mem_image.mpr ⟨b.val,(mem_cut G).mp v,e⟩
    intro l
    obtain ⟨j,v,rfl⟩ := mem_image.mp l
    have y : G j = G i := r j i (scope_same z p h _ _ w m)
    exact mem_image.mpr ⟨⟨j,y⟩,(mem_cut G).mpr v,rfl⟩
  exact (u (G i) β h (ρ i) ((e _ m).mpr a) m n).transfer e

theorem Informs.up (w : Warp (J α) ρ o h)
    {b : Answer W K} {r : W → K} (a : Raised z σ α.isLt ρ h b)
    (q : r ⬝ᵥ b.ray ≠ 0)
    (fixed : r h ≠ 0 → ∀ i, (z.stage (α.val+1)).bank.owner (ρ i) = none → i ∉ b.chosen)
    (u : Informs z σ α (b.chosen.image ρ)) :
    Informs z σ (α.val+1) (b.chosen.image ρ) := by
  intro β d i v m n
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ d) with e|e
  · have y : β = α := Fin.ext e
    subst β
    obtain ⟨i,x,rfl⟩ := mem_image.mp v
    obtain ⟨Q,k,l⟩ := a
    have p : Sectional.pull ρ (b.chosen.image ρ) = b.chosen := by
      ext; simp [w.span.inj.eq_iff]
    refine ⟨W,inferInstance,inferInstance,ρ,Q,w.span,p.symm ▸ k,fun j => ?_⟩
    have y := (vertical_ray K h).tests.mp ((j.tests h r).mp (l.tests.mpr q))
    rw [Star.dot_unit] at y
    exact fixed y i n x
  exact u β e i v m n

end
end FastLDMI.DTree
