import FastLDMI.Window.Total.Rate

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}
variable [DecidableEq K] {W W₁ : H V → Record (H V)} {X : Sheet (H V) K}
  {C : Clerk (H V) K} {κ : ℕ}

/-- The workspace carried across one boundary. The receipt functions
are the executable matrix probes; the display matrices are ghost. -/
structure Papers (V K : Type) where
  clerk : Clerk V K
  trace : Trace V
  cache : V → Record V
  keep : V → Bool

structure Prepared (E D : Data (H V) K) (r : H V → ℕ) (κ : ℕ)
    (a : Papers (H V) K) : Prop where
  book : Booked a.clerk a.trace E D κ
  draft : Cost.Draft a.clerk a.trace κ
  before : Bound.Before a.clerk a.trace E D r a.cache
  main : Bound.Main E
  compass : Compass a.clerk a.trace E D r a.keep

theorem source_key (x : Store V K) (t : Finset V) : Bound.Main (display x t) := by
  rintro (i|i) e
  · exact (e rfl).elim
  rfl

theorem fixed_source (a : C.Accurate x t κ) (q : Frontier x t z)
    (i : H V) (w : z.on i) (v : C.burst i = true) : (display x t).hub i = i := by
  have h : C.past.hub (C.past.hub i) = C.past.hub i := by
    rw [a.past.hub]; exact q.opens.proper.fix _
  have k := a.file _ h
  unfold Clerk.burst at v
  rw [← a.past.hub]
  generalize e : C.past.hub i = m at k v ⊢
  generalize y₀ : C.sheets m = o at k v
  cases k with
  | same => contradiction
  | @burst h x₀ f h₀ v₀ l₀ u y _ _ _ =>
    rw [a.past.hub] at e
    exact (q.arrival.secondary q.ordered q.covers u y e w).symm

theorem draft (a : C.Accurate x t κ) (q : Frontier x t z) : Cost.Draft C z κ := by
  intro i w
  obtain ⟨_,p,v,_⟩ := a.grant i q w
  refine ⟨p,v,?_⟩
  have h : C.past.hub (C.past.hub i) = C.past.hub i := by
    rw [a.past.hub];exact q.opens.proper.fix _
  have k := a.file _ h
  generalize e : C.past.hub i = m at k ⊢
  generalize y₀ : C.sheets m = o at k ⊢
  cases k with
  | same => intros; contradiction
  | burst _ _ _ _ n =>
    intro w l c
    cases c
    rw [← List.length_append,← List.toFinset_card_of_nodup n]
    exact card_le_univ _

end Total

end
end FastLDMI.Gliding
