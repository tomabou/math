import FastLDMI.Tier.Trail.Labels

/-! # The chosen axes are the disjoint union of old and fresh changes -/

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

theorem distinct (s : Selects want U Y u₀ z e t J)
    (h : Saved policy.threshold w o₀ ⟨c,Y,u₀⟩)
    (r : want = true → o₀ = c.saved) :
    ∀ i ∈ o₀ ∆ c.saved, e (inr (inl i)) ∉ J := by
  intro i j
  cases want with
  | true => simp [r rfl] at j
  | false => exact (s.2.2.1 rfl).2 i (h.free _ (mem_first.mpr j))

theorem union_change (x y z : Finset I) (i : I)
    (h : i ∈ x ∆ y → i ∉ y ∆ z) : i ∈ x ∆ z ↔ i ∈ x ∆ y ∨ i ∈ y ∆ z := by
  simp only [mem_symmDiff] at h ⊢
  tauto

theorem more (s : Selects want U Y u₀ z e t J)
    (h : Saved policy.threshold w o₀ ⟨c,Y,u₀⟩)
    (r : want = true → o₀ = c.saved)
    (g : Trust z e (pull e J) S θ Z)
    (q : S.book.mate = FastLDMI.mate)
    (x : physical (z.stage 0) (pull e J) = axes t (c.saved ∆ d))
    (α : Fin k) (b : Small z α) (i : Axes T I) (u : Rewrite.area z α i) :
    i ∈ axes ∅ (o₀ ∆ d) ↔ i ∈ axes ∅ (o₀ ∆ c.saved) ∨ i ∈ pull e J := by
  obtain ⟨j,v,m⟩ := labels g q u
  rw [identify b x u v,v.mem,v.mem]
  apply union_change
  intro y z
  exact distinct s h r _ y ((mem_pull ..).mp ((identify b x m (Or.inl rfl)).mpr z))

theorem rest (s : Selects want U Y u₀ z e t J)
    (r : want = true → o₀ = c.saved)
    (g : Trust z e (pull e J) S θ Z)
    (q : S.book.mate = FastLDMI.mate)
    (x : physical (z.stage 0) (pull e J) = axes t (c.saved ∆ d))
    (α : Fin k) (b : Small z α)
    (h : Hit (axes ∅ (o₀ ∆ c.saved)) (Rewrite.area z α))
    (y : EmptyOn Y (Rewrite.area z α))
    (i : Axes T I) (u : Rewrite.area z α i) : i ∉ pull e J := by
  cases want with
  | true =>
    obtain ⟨i,_,a⟩ := h
    simp [r rfl] at a
  | false =>
    obtain ⟨j,v,m⟩ := labels g q u
    intro n
    exact (s.2.2.1 rfl).2 j (y _ m) ((mem_pull ..).mp
      ((identify b x m (Or.inl rfl)).mpr ((identify b x u v).mp n)))

end
end FastLDMI.Tier.Trail
