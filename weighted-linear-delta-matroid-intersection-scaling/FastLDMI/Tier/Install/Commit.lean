import FastLDMI.Tier.Install.Projection

/-! # Connecting program output to the algebraic replay -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Install
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite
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


variable [DecidableEq K]

structure Committed (z : Route.Locus policy F) (r : Axis (Axes T I))
    (e : Axes T I ≃ Fin m) (B : Matrix (Axes T I) (Axes T I) K)
    (X : Stream.Square K m k) (c : Record I) (t : Finset T) (p : T → ℤ)
    (w : I → ℤ) (J : Finset (Fin m)) (f : Snapshot T I K) : Prop where
  visible : ∀ i : I, i ∈ f.saved.visible ↔
    ¬folded ((z.stage 0).nodes ((z.stage 0).m (inr (inl i))))
  saved : f.saved = corrected c f.saved.visible t p w (z.stage 0) (pull e J)
  trace : ∃ v R θ, Replay.Run z r e B X J v R ∧ Choice (z.stage 0) (pull e J) θ ∧
    f.bank = bin r (z.stage 0) θ (incoming e v) ∧
    f.tree = rebuild r FastLDMI.mate (z.stage 0) e F v (pull e J) θ

theorem execute_spec (A₀ : Axis T) (B₀ : Axis I)
    (y : Replay.Run z r e u₀.B X J v R) (h : k ≤ r.len)
    (q : Proposal z e u₀.B t J) (c : Record I) (p : T → ℤ) (w : I → ℤ) :
    (execute r A₀ B₀ c t p w (z.stage 0) e F v J).Ensures
      (Committed z r e u₀.B X c t p w J) (4200*(r.len+1)^2) := by
  refine ⟨?_,execute_time _ _ _ _ _ _ _ _ _ _ _ _ h⟩
  rw [execute_val]
  obtain ⟨θ,g⟩ := q.choice
  exact ⟨seen_val _ _,rfl,v,R,_,y,heads_choice r g,rfl,rfl⟩

namespace Committed
variable (y : Committed z r e u₀.B X c t p w J f)
include y

theorem balance :
    2*total w f.saved.saved + f.saved.offset =
      2*total w c.saved + c.offset + 2*(∑ i ∈ t,p i) := by
  rw [y.saved]
  exact corrected_value ..

theorem semantic (n : z.contact = Route.roots (z.stage 0))
    (g : z.stage k = beginFrom u₀ Y)
    (b : Seat A c U p w P u₀.toBed M) (l : Cache P Y All u₀ M)
    (s : t ⊆ U) (q : Proposal z e u₀.B t J) :
    Certified A f.saved (U \ t) p w f.bank f.tree := by
  obtain ⟨v,R,θ,h,d,m,o⟩ := y.trace
  rw [y.saved,m,o]
  exact Live.certify h n d (fun i => (y.visible i).mp) g b l s q.terminals

theorem account (h : Traverse.Valid policy (z.stage 0) a b)
    (v : Rewrite.Large (z.stage 0) policy.threshold)
    (n : r.len ≤ policy.threshold^2) (d : 0 < policy.threshold) :
    ∃ l u, Inventory.Account policy.threshold f.bank All l u ∧
      l ≤ a+2*policy.threshold ∧ u ≤ b+r.len^2 := by
  obtain ⟨v₀,R,θ,_,g,m,_⟩ := y.trace
  rw [m,r.length_eq]
  rw [r.length_eq] at n
  exact paid r h g v _ n d

end Committed


end
end FastLDMI.Tier.Install
