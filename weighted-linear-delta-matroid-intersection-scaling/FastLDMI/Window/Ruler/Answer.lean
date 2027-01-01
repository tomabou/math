import FastLDMI.Window.Ruler.Cap

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Gliding
open Polar Arbor Motion
noncomputable section
namespace Ruler
open Tier (Book Bin Cache)
open Tier.Sectional (Closed)
open Conform Canopy Patch Transit
open MM (Result)
open Arms.Dag (steps)

open Distance Numeric Numeric.Dispatch Ferry
variable {T I W K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
  [DecidableEq W] [Field K]
  {B : Tree T W} {S : Chart T I K} {D E : MatrixD (Axes T I) W}
  {P : Tier.Book (Axes T I) K} {Y : Tier.Bin (Axes T I) K}
  {L M : Polar.Change (Axes T I) K}
  {x y z : Store (Axes T I) K} {F J : Finset W} {t : Finset T}
  {A : Mat (Axes T I) K} {X : Matrix (Axes T I) (Axes T I) K}
  {u c θ l : ℤ} {d n N : ℕ} {i j : T} {a : Axes T I}
  {R : Axes T I → Prop} {σ τ : W → ℕ}
  {h : Axes T I → Bool}
  {β : MM.Bank} {ε γ : ℝ}

variable {α : I → ℤ} {y₀ : Numeric.Face T I K} {δ : T → ℤ} {p : I → Scaling.Mark}
    {κ k m r j₀ : ℕ} {q : W → Option ℕ} {bound : Option ℕ}
    {v₀ : W} {g : ℤ} {order : List W}
    {v : Axis (Axes T I)} {t₀ : Axis T} {w : Axis W} {i₀ : Axis I}
    {f : Tier.Install.Snapshot T I K} {z₀ : Zone} {data : LDMI.Check.Data T I}

structure Answer (B : Tree T W) (S : Chart T I K) (F : Finset W) (k d : ℕ) : Prop where
  pos : 0 < d
  bound : d ≤ k
  safe : ∀ v ∈ F, ∀ g, B.AtGap S v g → 2*(d : ℤ) ≤ g
  event : d < k → ∃ v ∈ F, B.AtGap S v (2*(d : ℤ))

theorem half (a : Numeric.Valid A α B y₀) (b : y₀.chart.stopped)
    (e : Endpoint B y₀.chart F (2*(k : ℤ)) l) (p : 0 < k) :
    Answer B y₀.chart F k (l / 2).toNat := by
  have u := e.bound
  have v := e.nonneg
  have q : 0 < l ∧ 2*((l / 2).toNat : ℤ) = l := by
    by_cases y : l = 2*(k : ℤ)
    · omega
    obtain ⟨i,_,h⟩ := e.event (by omega)
    have := h.pos a.signs a.aligned a.lower.nonneg b
    have := parity a h
    omega
  refine ⟨by omega,by omega,?_,?_⟩
  · rw [q.2];exact e.safe
  rw [q.2]
  exact fun h => e.event (by omega)

theorem Answer.expand (a : Answer B S F k d) (e : d < k) (h : k ≤ m) :
    Answer B S F m d :=
  ⟨a.pos,a.bound.trans h,a.safe,fun _ => a.event e⟩

theorem Answer.trigger (a : Answer B S F k d) (c : Ceiling B S F q k) :
    ∃ i ∈ F, q i = some d ∨ B.AtGap S i (2*(d : ℤ)) := by
  rcases a.bound.eq_or_lt with h|h
  · subst d
    rcases c.terminal with ⟨i,u,v⟩|⟨i,u,g,e,r⟩
    · exact ⟨i,u,.inl v⟩
    exact (r.not_ge (a.safe _ u _ e)).elim
  obtain ⟨i,u,v⟩ := a.event h
  exact ⟨i,u,.inr v⟩

theorem Answer.width (a : Answer B S F k d) (c : Ceiling B S F q k) :
    B.Width S F false q (duration F d) := by
  refine ⟨fun _ h => if_neg h,?_,?_,?_,by simp,?_,?_⟩
  · intro i h;rw [duration,if_pos h];exact a.pos
  · intro i h m e;rw [duration,if_pos h];exact a.bound.trans (c.bound _ h _ e)
  · intro i h;rw [duration,if_pos h];exact a.safe _ h
  · intro _ i h j g;rw [duration,duration,if_pos h,if_pos g]
  intro _
  obtain ⟨i,u,v⟩ := a.trigger c
  exact ⟨i,u,by rw [duration,if_pos u];exact v⟩

theorem early (a : Endpoint B S F (2*(k : ℤ)) l)
    (s : ∀ i ∈ F, ∀ g, B.AtGap S i g → 2*(k : ℤ) ≤ g) :
    l = 2*(k : ℤ) := by
  refine a.bound.eq_or_lt.resolve_right ?_
  intro h
  obtain ⟨i,w,p⟩ := a.event h
  exact h.not_ge (s _ w _ p)

theorem root_limit {m d : ℕ} (h : m ≤ 4*d) : root m ≤ 2*root d := by
  unfold root
  have z := Nat.lt_succ_sqrt d
  have a := Nat.sqrt_lt.mpr (show m < (2*(d.sqrt+1))*(2*(d.sqrt+1)) by
    nlinarith)
  omega

end Ruler

end
end FastLDMI.Gliding
