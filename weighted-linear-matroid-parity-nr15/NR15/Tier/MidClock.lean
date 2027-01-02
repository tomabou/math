import NR15.Tier.MidNext
/-! A deterministic middle-band loop with a hidden comparison witness
and a potential for the postponed arithmetic. The public state can be
strictly smaller than the logical state. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Mid
open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail
open NR15.Tier.Study (span radius radius_bound)
open Finset
variable {F : Type} [Field F] [DecidableEq F] {σ δ : ℝ}
  {t : Stage F} {h b q f n d k l g u a j m : ℕ}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {B C : Counts}

structure Engine (F : Type) [Field F] [DecidableEq F] (S X : Type) where
  pack : S → X
  start : Stage F → Digit.Frame F → S
  finish : Stage F → S → Digit.Frame F
  run : Stage F → S → S
  valid : Stage F → S → Prop
  peek : (t : Stage F) → S → t.Snapshot
  stored : (t : Stage F) → S → Selection t.pairs
  potential : Stage F → S → ℕ
  fuel : Stage F → S → ℕ
  factor : Stage F → ℕ

variable {S Z : Type} (r : Engine F S Z)
def large (t : Stage F) (s : S) : Prop :=
  cutoff (radius t) < (r.peek t s).live.card

namespace Engine

structure Launch (t : Stage F) (x : Digit.Frame F) (n : ℕ) : Prop where
  trimmed : Station.Trimmed t x (span t)
  tiny : (t.read x).live.card ≤ n*radius t
  past : ∃ B, Prefix t.array.matrix t.charge t.first (t.read x) B
  clear : Summit.Clear t (t.read x)

end Engine

structure Runs (n : ℕ) : Prop where
  factor : ∀ t, 0 < r.factor t
  begins : ∀ t x, Engine.Launch t x n →
    r.valid t (r.start t x) ∧ r.peek t (r.start t x) = t.read x ∧
    r.stored t (r.start t x) = (t.read x).chosen ∧
    r.potential t (r.start t x) ≤ radius t*radius t*radius t
  follows : ∀ t s, r.valid t s → large r t s →
    r.valid t (r.run t s) ∧
    ∃ m, Next t (r.factor t) (r.peek t s) (r.stored t s)
      (r.peek t (r.run t s)) (r.stored t (r.run t s)) m ∧
      r.fuel t s + r.potential t (r.run t s) ≤ r.potential t s + m
  holds : ∀ t s, r.valid t s → ¬large r t s → r.run t s = s ∧ r.fuel t s = 0
  complete : ∀ t s, r.valid t s → ¬large r t s →
    Station.Trimmed t (r.finish t s) (span t) ∧
    (t.read (r.finish t s)).live = (r.peek t s).live ∧
    ∃ C, Prefix t.array.matrix t.charge (r.peek t s) (t.read (r.finish t s)) C

namespace Engine
variable {r} {x : Digit.Frame F}

def clock (r : Engine F S Z) (t : Stage F) (x : Digit.Frame F) (i : ℕ) :=
  (r.run t)^[i] (r.start t x)
def used (r : Engine F S Z) (t : Stage F) (x : Digit.Frame F) (i : ℕ) :=
  ∑ j ∈ range i, r.fuel t (r.clock t x j)

theorem succ (r : Engine F S Z) (t : Stage F) (x : Digit.Frame F) (i : ℕ) :
    r.clock t x (i+1) = r.run t (r.clock t x i) := Function.iterate_succ_apply' ..

local notation "R" => radius t
local notation "U" => t.read x
local notation "c" => r.clock t x
local notation "p" => r.potential t
local notation "E" => energy R

variable (e : Runs r n) (z : Launch t x n)
include e z

theorem trace (i : ℕ) :
    r.valid t (c i) ∧ ∃ C u a l k g,
      On t (r.factor t) U (r.peek t (c i)) (r.stored t (c i)) C u a l k g ∧
      (large r t (c i) → i ≤ g + C.special) ∧
      r.used t x i + p (c i) ≤ R*R*R + E g k l C.special := by
  induction i with
  | zero =>
    obtain ⟨h,u,f,b⟩ := e.begins t x z
    change r.valid t (r.start t x) ∧ _
    refine ⟨h,Counts.zero,R*2,0,0,0,0,?_,fun _ => Nat.zero_le _,?_⟩
    · rw [show c 0 = r.start t x by rfl,u,f]
      exact Execution.start z.trimmed.prepared.valid
    simpa [used,energy,volume,Counts.zero,clock] using b
  | succ i ih =>
    obtain ⟨h,C,u,a,l,k,g,w,m,b⟩ := ih
    rw [succ,used,sum_range_succ]
    by_cases y : large r t (c i)
    · obtain ⟨v,n,q,d⟩ := e.follows t _ h y
      obtain ⟨_,_,_,_,_,_,r₀,r₁,r₂⟩ := q _ _ _ _ _ _ _ w
      refine ⟨v,_,_,_,_,_,_,r₀,fun _ => (Nat.succ_le_succ (m y)).trans r₁,?_⟩
      unfold used at b
      omega
    obtain ⟨r₀,r₁⟩ := e.holds t _ h y
    rw [r₀,r₁,add_zero]
    exact ⟨h,C,u,a,l,k,g,w,fun q => (y q).elim,b⟩

end Engine
end NR15.Mid
