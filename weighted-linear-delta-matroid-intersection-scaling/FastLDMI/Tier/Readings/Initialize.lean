import FastLDMI.Tier.Readings.Seed

/-! # Allocation and execution of the paid sparse history pass -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Readings
open Polar Bundle Arbor Motion Port Sectional Traverse Expose WeakPrice Balance Chronology Pulse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {r t : Balance.Moment V} {j₀ : Balance.Cut V} {E : List (Balance.Cut V)}
  {σ τ₀ : V → V} {p : V → ℤ} {w : ℕ → Point V K} {G H : Point V K}
  {O : Matrix V V K} {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


variable {b₀ b₁ : Booklet V K}
  {χ : V → List V} {ds : List V} {T₀ : Agenda V}

variable {b₂ b₃ : Desk V K}

def singleton (v : Axis V) := tab v fun i => do
  let t ← ref ([] : List V)
  Pulse.cons i t

theorem singleton_time (v : Axis V) : (singleton v).time ≤ 4+v.len*11 :=
  tab_le v (n:=7) (fun _ => le_rfl)

def seed (v : Axis V) (σ : V → V) (y : Traverse.State V K) := do
  let X ← diagonal K v
  let l ← reserve v σ
  let g ← tab v ref
  let b ← ref (Booklet.mk X l g)
  let c ← singleton v
  let t ← startAt v y
  ref (Desk.mk b c t)

theorem seed_val (v : Axis V) (σ : V → V) (y : Traverse.State V K) :
    (seed v σ y).val = initial v y σ := by
  simp only [seed,bind_val,ref_val,diagonal_val,reserve_val,startAt_val]
  rfl

theorem seed_time (v : Axis V) (σ : V → V) (y : Traverse.State V K) :
    (seed v σ y).time ≤ 60+v.len*80+v.len^2*11 := by
  have p := diagonal_cost K v
  have u := tab_le v (p:=ref) (n:=1) (fun _ => le_rfl)
  have w := reserve_cost v σ
  have l := singleton_time v
  have x := startAt_time v y
  simp only [seed,bind_time,ref_time,ref_val]
  linarith

def recover (v : Axis V) (σ : V → V) (y : Traverse.State V K)
    (es : List (Traverse.Entry V K)) := do
  let b ← seed v σ y
  walk (event v) b es

theorem recover_ok (v : Axis V) (r : Expose.Path s P y M es x L) (t : Tiny.seats P.mate)
    (s₀ : s ≤ R*s) (s₁ : R*s ≤ m) (v₀ : v.len ≤ n) (m₀ : m^2 ≤ 4*n) :
    (recover v P.mate y es).Ensures (fun b => ∃ A X, Current s P y M es x L A X b)
      (1200*(n+1)^2) := by
  unfold recover
  refine Ensures.mono (Pulse.fixed (seed_val ..) (seed_time ..) (result v r t)) ?_
  have u := fee_rate v₀ s₁ s₀ m₀
  nlinarith [Nat.mul_le_mul v₀ v₀]
end
end FastLDMI.Tier.Readings
