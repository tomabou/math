import FastLDMI.Tier.Exit
import FastLDMI.Tier.Flux.Immediate

/-! # What the numerical layer needs to know about a transition -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Flux
open Polar Arbor Sectional Numeric Scaling Traverse Pulse Rewrite Install Numeric.Dynamic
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


structure Effect (policy : Policy) (A : Mat (Axes T I) K) (c : Record I)
    (U t : Finset T) (p : T → ℤ) (w : I → ℤ) (f : Snapshot T I K) : Prop where
  certified : Certified A f.saved (U \ t) p w f.bank f.tree
  value : 2*total w f.saved.saved + f.saved.offset =
    2*total w c.saved + c.offset + 2*(∑ i ∈ t,p i)
  reading : Reached policy f
  observed : c.saved ∆ f.saved.saved ⊆ f.saved.visible
  direct : policy.limit = some 0 → f.saved.visible ⊆ c.visible
  complete : policy.limit = none → f.saved.visible = univ
  empty : policy.limit = none → EmptyOn f.bank All
  clear : ∀ t, policy.within t → Clear f.bank All f.tree t

variable [DecidableEq K]

theorem available (v : Committed z r e u₀.B X c t p w J f)
    (a : z.stage k = beginFrom u₀ Y) (s : policy.limit = some 0)
    (n : Known c Y) : f.saved.visible ⊆ c.visible := by
  intro i h
  have d := (v.visible i).mp h
  obtain ⟨_,_,g⟩ := z.valid 0
  apply (n i).mpr
  have b := stationary z s (inr (inl i)) _ le_rfl
  rw [a] at b
  exact b.symm.trans (unowned g _ d)

theorem complete (v : Committed z r e u₀.B X c t p w J f) (h : policy.limit = none) :
    f.saved.visible = univ := by
  apply eq_univ_of_forall
  intro i
  apply (v.visible i).mpr
  let j : Axes T I := inr (inl i)
  have g := z.fixed 0 j
  change ¬folded ((z.stage 0).nodes ((z.stage 0).m j))
  cases t : (z.stage 0).nodes ((z.stage 0).m j) with
  | point | pair => exact id
  | fork =>
    apply False.elim
    exact z.bottom _ _ _ _ _ ⟨g,t,fun _ _ u => by rw [h] at u; contradiction⟩

theorem fully_clear (v : Committed z r e u₀.B X c t p w J f) (h : policy.limit = none) :
    EmptyOn f.bank All := by
  intro i _
  obtain ⟨v₀,R,θ,_,a,m,_⟩ := v.trace
  rw [m,owner _ _ a]
  have g := z.fixed 0 i
  cases t : (z.stage 0).nodes ((z.stage 0).m i) with
  | point | pair => exact id
  | fork =>
    apply False.elim
    exact z.bottom _ _ _ _ _ ⟨g,t,fun _ _ u => by rw [h] at u; contradiction⟩

theorem effect (v : Committed z r e u₀.B X c t p w J f) (q : Proposal z e u₀.B t J)
    (n : z.contact = Route.roots (z.stage 0))
    (g : z.stage k = beginFrom u₀ Y)
    (b : Seat A c U p w P u₀.toBed M) (l : Cache P Y All u₀ M)
    (k : Known c Y) (d : t ⊆ U) :
    Effect policy A c U t p w f :=
  ⟨v.semantic n g b l d q,v.balance,reached v g,fun i h => ((flipped v i).mp h).2,
    fun s => available v g s k,complete v,fully_clear v,fun _ o => v.clear (large z.bottom) o g⟩


end
end FastLDMI.Tier.Flux
