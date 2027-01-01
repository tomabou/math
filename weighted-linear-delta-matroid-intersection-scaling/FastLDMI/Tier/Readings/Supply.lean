import FastLDMI.Tier.Readings.Productive

/-! # Verified issue cost for every legal depth and price change -/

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

variable {ε S T₀' B₀ C₀ : ℝ} {g₀ : MM.Kernels} {γ d₀ : ℕ}

def finish (v : Axis V) (σ : V → V)
    (p : Traverse.State V K × Stream.Report V K v.len) := do
  let y ← Pulse.fst p
  let j ← Pulse.snd p
  let l ← ref j.tape
  let b ← recover v σ y l
  pack v y j b

theorem finish_ok (m₀ : Service.Size v.len n m d₀) (s₀ : s ≤ R*s)
    (r : Tiny.Quote m s R P Q Y u L D J)
    {w : Traverse.State V K × Stream.Report V K v.len}
    (h : OpenedAt m s R P Q Y u L D J v w) :
    (finish v P.mate w).Ensures (Issued m s R n P Q Y u L D J)
      (8+(1200*(n+1)^2+1+50*(n+1)^2)) := by
  obtain ⟨a,b,o⟩ := h.output
  obtain ⟨M,d,z⟩ := h.path
  have v₀ : v.len ≤ n := by have := m₀.large;omega
  unfold finish
  rw [show 8 = 3+ (3+2) by decide,Nat.add_assoc 3,Nat.add_assoc 3 2]
  refine Pulse.fixed (p:=Pulse.fst _) rfl le_rfl ?_
  refine Pulse.fixed (p:=Pulse.snd _) rfl le_rfl ?_
  refine Pulse.local_read ?_
  refine (recover_ok v d r.room s₀ r.height v₀ m₀.height).then_do ?_
  rintro b ⟨A,X,c⟩
  exact ⟨delivered r o d z c v₀,pack_time _ _ _ _ v₀⟩

variable [DecidableEq K]

def issue (v : Axis V) (g : MM.Kernels) : Issue V K :=
  fun s Y u σ => do
    let p ← uncover v g s Y u
    finish v σ p

def rate (γ : ℕ) := 120016*γ+1260

theorem supply (m₀ : Service.Size v.len n m d₀) (c₀ : Service.Currency B₀ C₀ ε n γ)
    (c : MM.Realizes g₀ ε S T₀' B₀ C₀) (r₁ : 1 ≤ R) :
    Issues (issue v g₀ : Issue V K) m s R n (rate γ) := by
  intro P Q Y u L D J r
  have e : s ≤ R*s := Nat.le_mul_of_pos_left s r₁
  unfold issue
  refine Ensures.mono ((covered m₀ c₀ c e r).then_do (fun _ h => finish_ok m₀ e r h)) ?_
  have u := Nat.le_mul_of_pos_right ((n+1)^2) (Numeric.Dispatch.root_pos (R*s))
  unfold issueFee rate
  linarith [Nat.zero_le n,Nat.zero_le (n*n)]
end
end FastLDMI.Tier.Readings
