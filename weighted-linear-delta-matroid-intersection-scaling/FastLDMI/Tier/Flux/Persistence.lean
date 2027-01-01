import FastLDMI.Tier.Flux.Window
import FastLDMI.Numeric.Dynamic.Observation

/-! # Exposure and the monotonicity required by the margin loop -/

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


def Known (c : Record I) (Y : Bin (Axes T I) K) :=
  ∀ i : I, i ∈ c.visible ↔ Y.owner (inr (inl i)) = none

structure Reached (policy : Policy) (f : Snapshot T I K) : Prop where
  free : Known f.saved f.bank
  proof : ∀ i ∈ f.saved.visible, Readable policy (beginFrom f.tree f.bank) (inr (inl i))

def Stable (Y : Bin (Axes T I) K) (e : Axes T I ≃ Fin m) (J : Finset (Fin m)) :=
  ∀ i : I, Y.owner (inr (inl i)) = none → e (inr (inl i)) ∉ J

variable [DecidableEq K]

theorem known (h : Committed z r e u₀.B X c t p w J f) :
    Known f.saved f.bank := by
  intro i
  obtain ⟨v,R,θ,_,a,m,_⟩ := h.trace
  rw [h.visible,m,owner _ _ a]

theorem reached (h : Committed z r e u₀.B X c t p w J f)
    (a : z.stage k = beginFrom u₀ Y) : Reached policy f := by
  refine ⟨known h,fun i v => ?_⟩
  obtain ⟨v₀,R,θ,y,q,m,b⟩ := h.trace
  rw [m,b]
  exact path_finish y q ((h.visible i).mp v) _ a

theorem remains (h : Committed z r e u₀.B X c t p w J f)
    {old : Policy} (a : z.stage k = beginFrom u₀ Y)
    (l : Reached old ⟨c,Y,u₀⟩) (s : ExtendsPolicy old policy) :
    c.visible ⊆ f.saved.visible := by
  intro i n
  apply (h.visible i).mpr
  apply exposed
  rw [a]
  have u := l.proof i n
  exact ⟨u.1,relax s u.2⟩

theorem flipped (h : Committed z r e u₀.B X c t p w J f) (i : I) :
    i ∈ c.saved ∆ f.saved.saved ↔
      e (inr (inl i)) ∈ J ∧ i ∈ f.saved.visible := by
  have y : c.saved ∆ f.saved.saved = hits (physical (z.stage 0) (pull e J)) := by
    rw [h.saved,corrected,stamped]
    exact LDMI.xor_cancel ..
  rw [y,h.visible]
  simp [hits]

theorem continues (h : Committed z r e u₀.B X c t p w J f)
    (s : Stable Y e J) (v : Known c Y) {o : Finset I} (a : o ∆ c.saved ⊆ c.visible) :
    Extends o c.saved f.saved.saved := by
  intro i n
  have u : i ∈ o ∆ c.saved := by
    by_cases x : i ∈ o <;> by_cases y : i ∈ c.saved <;>
      simp [Bits.flag,mem_symmDiff,x,y] at n ⊢
  have b : i ∉ c.saved ∆ f.saved.saved :=
    fun g => s i ((v i).mp (a u)) ((flipped h i).mp g).1
  by_cases x : i ∈ c.saved <;> by_cases y : i ∈ f.saved.saved <;>
    simp [Bits.flag,mem_symmDiff,x,y] at b ⊢


end
end FastLDMI.Tier.Flux
