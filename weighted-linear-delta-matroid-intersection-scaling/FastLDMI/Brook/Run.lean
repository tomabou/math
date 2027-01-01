import FastLDMI.Brook.Loop

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Brook
open Polar Arbor Unroll Isle
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P Q : Input V K} {D C E : Finset V} {A B L N : Matrix V V K} {i j h : V}
  {n k t a z m M p u : ℕ} {s : Fin k → Event V K} {o : Event V K}
  {path : Path P D s} {x y : Store V K} {f : V → K} {b : Bed V K}
  {l : ℤ} {τ : Twig V K} {q : V → ℤ}
open Crossing Stash
open Small Motion Stability Tower
open scoped Classical
variable {G : Finset V} {d : Decision V K} {α : ℤ} {μ : V → V}
variable {g : Grove.Code.Result V K} {o' : Event V K} {ζ : Option (Event V K)}
variable {W : Type} [Fintype W] [DecidableEq W] {Y : Matrix W V K}
variable [DecidableEq K]
open Crest Pulse
variable {v : Axis V} {w : Axis W} {Z : Matrix V W K} {ρ : List (Event V K)}
open Rise Current
variable {T : MM.Seed} {R β c y₀ u₀ v₀ : ℕ} {J : Finset V}
    {Z₀ : Matrix V W K} {fast : Bool}

variable {e₀ : Current.Entry V K} {l₀ l₁ l₂ : List (Current.Entry V K)} {x₀ : Store V K}
    {U : Type} [DecidableEq U] [Fintype U] {e : U → V} {Y₀ Y₁ : Matrix V V K}
    {g₀ : V → K} {f' : V → K}


def Checks (M R a : ℕ) (D E C : Finset V) (P : Input V K) (j : V)
    (x : Store V K) (L : Matrix V V K) (α : ℤ) (f : V → K) (l : ℤ)
    (p : Pulse (Output V K)) : Prop :=
  (∃ Y g, Segment M R a D E C P j x L α f l p.val.1 Y g p.val.2) ∧
    (p.time:ℤ) ≤ 6+83000*Meter.cost M (M^2) R C x p.val.1 l

theorem tail_ok (z₀ : Scene P C x L) (t₀ : Beam C x.q α f)
    (n₀ : Normal C x) (r₀ : Ready M R a D E C j) (s₀ : v.len ≤ M^2)
    (h : V) (k : ℕ) :
    Checks M R a D E C P j x L α f k (tail v C h P.mate k x α f) := by
  induction k generalizing x L α f with
  | zero =>
    rw [Int.natCast_zero]
    refine ⟨⟨L,f,Brook.refl z₀ t₀ n₀⟩,?_⟩
    change (6:ℤ) ≤ 6+83000*Meter.cost M (M^2) R C x x 0
    rw [Meter.cost,Meter.work_zero,mul_zero,add_zero]
  | succ k ih =>
    obtain ⟨b,y⟩ := once z₀ t₀ n₀ r₀ s₀ h
    obtain ⟨⟨N,g,d⟩,r⟩ := ih b.pass.scene b.pass.beam b.normal
    obtain ⟨p,w⟩ := tail_succ v C h P.mate k x α f
    rw [Int.natCast_succ,add_comm (k:ℤ)]
    unfold Checks
    rw [p]
    refine ⟨⟨N,g,b.cat d⟩,?_⟩
    rw [cost_add M R C x (Grove.Code.run v C h P.mate x α f).val.store]
    simp only [Prod.fst]
    omega

def run (v : Axis V) (C : Finset V) (h : V) (μ : V → V) (l : ℤ)
    (x : Store V K) (α : ℤ) (f : V → K) := do
  let k ← Pulse.toNat l
  tail v C h μ k x α f

theorem run_ok (z₀ : Scene P C x L) (t₀ : Beam C x.q α f)
    (n₀ : Normal C x) (r₀ : Ready M R a D E C j) (s₀ : v.len ≤ M^2)
    (h : V) (w : 0 ≤ l) :
    let p := run v C h P.mate l x α f
    (∃ N g, Segment M R a D E C P j x L α f l p.val.1 N g p.val.2) ∧
      (p.time:ℤ) ≤ 16+83000*Meter.cost M (M^2) R C x p.val.1 l := by
  have b := tail_ok z₀ t₀ n₀ r₀ s₀ h l.toNat
  rw [Int.toNat_of_nonneg w] at b
  simp only [run,bind_val,bind_time,toNat_val]
  exact ⟨b.1,by have := b.2;have := toNat_le l;omega⟩


end
end FastLDMI.Brook
