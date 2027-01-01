import FastLDMI.DTree.Power
import FastLDMI.Tier.Branch

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.DTree
open Polar Bundle
noncomputable section

variable {V K I T : Type} [Field K] [Fintype V] [Fintype I] [Fintype T]
    [DecidableEq V] [DecidableEq I] [DecidableEq T] {g : V → I}
    {a : Heads g} {P : Family g K} {E : Matrix T T K}
    {F : Matrix T V K} {B : Matrix V V K} {f r : V → K} {h i : V}

/-! # Existence of all nonzero trials at an old positive component -/

theorem force {t : Table.Tables g K} {l : ℤ}
    (m : ((Table.node g t B h f).rise h l).Good h)
    (o : (Table.node g t B h f).Ordinary) (c : ∀ i, (t i).Good (a i))
    (b : Alt B) (u : Respects (-(Table.join g t).q) (Table.join g t).q B)
    (d : Ready (Table.join g t).q h f) (p : 0 < l) :
    Power (Port.hub a) (tight (Table.join g t).q B) h (exactRow (Table.join g t).q h f) := by
  intro r n w
  apply (Port.arm_iff (fun i => (c i).full) (tight_alt b _) d.exact.unit n w).mp
  obtain ⟨P,⟨J,j,e⟩,k⟩ := m.full.tests r n
  obtain ⟨R,_,s,_,x⟩ := o.down j p e
  have safe := fun i => (c i).toSafe
  obtain ⟨Q,v,y⟩ := (Table.safe_join safe).unact s (fuse_price d b u)
  obtain ⟨F,t₀,h₀⟩ := Table.split_tight safe j v
  rw [fuse_lead d b u] at y
  refine ⟨F,fun i => ⟨_,j i,t₀ i⟩,?_⟩
  exact (((h₀.map _).trans y).tests _ _).mpr ((x _).mpr k)

open Tier Arbor

omit [Fintype V] in
theorem branch_force {U : Type} [Fintype U] [DecidableEq U] {e : U → V}
    {P : Book V K} {C : V → Prop} {q : V → ℤ} {M A : Polar.Change V K}
    {l : ℤ} {x : Bed V K} {k : U}
    {a : Heads (name (x.m ∘ e))} (z : Branch P C h q M l f x A)
    (s : Span C e) (d : e k = h) (t : ∀ j, e (a j).val = j.val) :
    Power (Port.hub a) (tight (x.q ∘ e) (x.B.submatrix e e)) k
      (exactRow (x.q ∘ e) k (f ∘ e)) := by
  have r := z.good s d
  have u := z.base s
  rw [← z.lower s d] at r u
  have v : (Table.join (name (x.m ∘ e)) (P.parts e x.q A (name (x.m ∘ e)))).q = x.q ∘ e := by
    rw [z.low.merge s]; rfl
  have w := force r u (z.low.children s t) (z.low.alt s)
    (by rw [v]; exact z.low.allowed s) (by rw [v]; exact z.row s d) z.positive
  rw [v] at w
  exact w

end
end FastLDMI.DTree
