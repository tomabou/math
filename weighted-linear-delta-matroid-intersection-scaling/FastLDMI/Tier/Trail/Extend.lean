import FastLDMI.Tier.Trail.Union

/-! # Retaining the marked support and exact responses as the margin grows -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Trail
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic Flux Service
noncomputable section
variable {T I K : Type} [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]
  {A : Mat (Axes T I) K} {c : Record I} {U t : Finset T} {p : T → ℤ} {w : I → ℤ}
  {P Q : Book (Axes T I) K} {u u₀ : Store (Axes T I) K} {Y Z : Bin (Axes T I) K}
  {M N : Polar.Change (Axes T I) K} {C d : Finset I}
  {D : Finset (Axes T I)} {x : Traverse.State (Axes T I) K}
  {S : Selection (Axes T I) K} {o : Axes T I → ℤ}

variable {m k : ℕ} {e : Axes T I ≃ Fin m} {r : Axis (Axes T I)}
  {F : Stream.Jobs (Axes T I) K k} {J : Finset (Fin m)}
  {X : Stream.Square K m k} {R : Matrix (Fin k) (Fin m) K} {v : Reform.Archive K k m}
  {policy : Policy} {z : Route.Locus policy F} {θ : Axes T I → Axes T I}

variable {a b : ℕ} {L G W d₀ H M₀ N₀ u' s' : ℕ}
  {S₀ T₀ B₀ C₀ ε : ℝ} {g₀ : MM.Kernels}
  {f : Snapshot T I K} {j : Stream.Report (Axes T I) K r.len}


variable {V : Type} {B : Numeric.Tree T V} {α : I → ℤ} {y y' : Face T I K}
  {want : Bool} {o₀ v₀ w₀ : Finset I} {base : I → Mark} {g : Snapshot T I K}

variable [DecidableEq K]


open Track

def Extend (m : ℕ) (w : I → ℤ) (want : Bool) (y f : Snapshot T I K) :=
  ∀ o, Saved m w o y → (want = true → o = y.saved.saved) →
    o ∆ f.saved.saved ⊆ f.saved.visible → Saved m w o f

theorem Extend.first (h : Extend m w want g f) (j : g.saved.saved ∆ f.saved.saved ⊆ f.saved.visible) :
    Saved m w g.saved.saved f :=
  h _ (Saved.first ..) (fun _ => rfl) j

theorem flip (g : Rewrite.Witness P c U p w)
    (x : physical (z.stage 0) (pull e J) = axes t (c.saved ∆ d)) :
    flipPrice P.pay (physical (z.stage 0) (pull e J)) = fee T w d := by
  rw [x,g.pay]
  ext i
  rcases i with i|(i|i) <;>
    simp [fee,flipPrice,change,mem_symmDiff] <;>
    split_ifs <;> first | rfl | omega | tauto

theorem extend (l : Committed z r e u₀.B X c t p w J f)
    (s : Selects want U Y u₀ z e t J)
    (i : DTree.Informs z e k (pull e J))
    (n : z.contact = Route.roots (z.stage 0))
    (u : z.stage k = beginFrom u₀ Y)
    (a : Seat A c U p w P u₀.toBed M) (b : Cache P Y All u₀ M) :
    Extend policy.threshold w want ⟨c,Y,u₀⟩ f := by
  intro old h eq visible
  have y : Rewrite.Witness P c U p w := a.input
  obtain ⟨v,R,θ,t₀,j,m,d⟩ := l.trace
  let Q := remark P ∅
  have q : Rewrite.Witness Q c U p w := y.relabel ∅
  have x := switched l (Flux.picked t₀ s.2.2.2 n u a b)
  have z₀ := seen (l.semantic n u a b s.1 s.2.2.2) (Flux.known l) visible
  rw [m] at z₀
  have tr : Trust z e (pull e J) (selection Q (z.stage 0) (pull e J)) θ
      (bin r (z.stage 0) θ (incoming e v)) := by
    refine ⟨i,n,j,rfl,?_,fun _ w => w.clear j _ _⟩
    rw [u]
    exact Available.root (y.compatible _ _ _) b
  have p : Growth z e (pull e J) (axes ∅ (old ∆ c.saved)) (axes ∅ (old ∆ f.saved.saved))
      (selection Q (z.stage 0) (pull e J)) θ (bin r (z.stage 0) θ (incoming e v)) Y := by
    refine ⟨tr,?_,more s h eq tr q.mate x,rest s eq tr q.mate x,z₀⟩
    simp only [u,selection,q.mate,q.pay]
    exact h
  have j : Exposed (z.stage 0) (∅ : Finset I) := by simp [Exposed]
  have w := restore p t₀ (j.unmarked P) u
  dsimp only at w
  rw [flip q x,q.mate] at w
  rw [Saved,m,d]
  exact w

end
end FastLDMI.Tier.Trail
