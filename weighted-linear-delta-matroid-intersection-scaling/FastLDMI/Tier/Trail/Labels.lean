import FastLDMI.Tier.Trail.Saved

/-! # Both axes of a changed pair carry the same signal -/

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
variable {i : Axes T I} {α₀ : Fin k}

def member (j : I) (i : Axes T I) := i = inr (inl j) ∨ i = inr (inr j)

theorem member.mem {j : I} (a : member j i) (d : Finset I) (t : Finset T) :
    i ∈ axes t d ↔ j ∈ d := by
  rcases a with rfl|rfl
  · exact mem_first
  exact mem_second

theorem labels (h : Trust z e (pull e J) S θ Z)
    (s : S.book.mate = FastLDMI.mate) (t : Rewrite.area z α₀ i) :
    ∃ j, member j i ∧ Rewrite.area z α₀ (inr (inl j)) := by
  obtain ⟨E,B,x,v⟩ := h.stakes.active e α₀
  obtain ⟨_,_,_,_,r⟩ := Origin.load e (z.step α₀) v
  have n := r.ordinary _ t
  have y := v.face.mate _ t
  rw [←x.mate _ t,s] at n y
  rcases i with i|i|i
  · exact (n rfl).elim
  · exact ⟨i,Or.inl rfl,t⟩
  exact ⟨i,Or.inr rfl,y⟩

theorem identify (b : Small z α₀)
    (x : physical (z.stage 0) (pull e J) = axes t d)
    (y : Rewrite.area z α₀ i) {j : I} (w : member j i) :
    i ∈ pull e J ↔ j ∈ d := by
  rw [←b.pick y,x]
  exact w.mem _ _

theorem switched (h : Committed z r e u₀.B X c t p w J f)
    (x : physical (z.stage 0) (pull e J) = axes t (hits (physical (z.stage 0) (pull e J)))) :
    physical (z.stage 0) (pull e J) = axes t (c.saved ∆ f.saved.saved) := by
  rw [h.saved,corrected,stamped,LDMI.xor_cancel]
  exact x

end
end FastLDMI.Tier.Trail
