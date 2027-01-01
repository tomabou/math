import FastLDMI.Tier.Rewrite.Single

/-! # No single terminal participates in an opening -/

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


theorem step_out {x y : Traverse.State V K} {s : Traverse.Entry V K}
    (g : Route.Step policy x s y) (o : ∃ a b, Valid policy y a b)
    (e : V ≃ Fin m) (p : Alone x i) : i ∉ s.item.scope := by
  intro n
  obtain ⟨_,_,q⟩ := o
  have c := (g.scope i).mp n
  have t : y.m s.item.hub = s.item.hub := by rw [←c,q.fixed]
  obtain ⟨_,_,u⟩ := q.stored t
  obtain ⟨P,A,f,b,z⟩ := Origin.load e g u
  have k := z.children i c
  rw [p.1,p.2] at k
  have w : P.mate i = i := by cases k with | point _ a => exact a.fixed
  exact z.ordinary _ c ((z.mate i c).trans w)

theorem alone_up (p : Alone (z.stage 0) i) (e : V ≃ Fin m) (d : j₀ ≤ k) :
    Alone (z.stage j₀) i := by
  induction j₀ with
  | zero => exact p
  | succ j ih =>
    let α : Fin k := ⟨j,d⟩
    have a := ih α.isLt.le
    have v := z.step α
    obtain ⟨s,_,t⟩ := v.outside (step_out v (z.valid _) e a)
    exact ⟨s.symm.trans a.1,t.symm.trans a.2⟩

theorem point_out (p : Alone (z.stage 0) i) (e : V ≃ Fin m) (α : Fin k) :
    i ∉ (F α).item.scope :=
  step_out (z.step α) (z.valid _) e (alone_up p e α.isLt.le)

theorem choice_pattern {n₀ n₁ : ℕ} {y : Traverse.State V K} (q : Valid policy y n₀ n₁)
    (p : Choice y D θ) (t : y.m i = i) (v : y.nodes i ≠ .point) (g : i ∈ D) :
    ∃ j, y.m j = i ∧ ∀ l, y.m l = i → (l ∈ D ↔ l ∈ pattern j i) := by
  cases k : y.nodes i with
  | point => exact (v k).elim
  | fork =>
    have x : folded (y.nodes i) := by rw [k]; trivial
    exact ⟨θ i,p.within i t,p.hub i t x⟩
  | pair R J =>
    obtain ⟨P,M,u⟩ := q.stored t
    rw [k] at u
    cases u with
    | pair _ w =>
      have n : i ≠ P.mate i := w.ne
      refine ⟨P.mate i,(w.two _).mpr (Or.inr rfl),?_⟩
      intro l b
      rw [p.leaf i R J t k l b]
      rcases (show l = i ∨ l = P.mate i from (w.two l).mp b) with rfl|rfl <;>
        simp [g,pattern,mem_symmDiff,n,n.symm]

end
end FastLDMI.Tier.Rewrite
