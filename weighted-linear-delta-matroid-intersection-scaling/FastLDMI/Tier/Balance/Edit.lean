import FastLDMI.Tier.Balance.Run

/-! # Combining the balanced repair with a charged old-history constructor -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Balance
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice RestorePrice
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {R : Matrix V V K}

variable {σ τ : V → V}

variable {F G E : Matrix V V K}

variable {w l : ℤ} {k : V → V}

variable {g₁ g₂ : V → V} {q₁ q₂ : V → ℤ}

variable {X₀ X₁ : Matrix V V K}

variable {u₀ u₁ u₂ : Point V K}

variable {ξ : Base V K} {w₀ w₁ w₂ : Tiny.Work V K}

variable {v : Axis V}

variable {s : ℕ} {α β : RestorePrice.Jobs V K} {ρ : RestorePrice.Move V}


variable {r₀ r₁ : Moment V} {c₀ c₁ : Cut V} {T : Agenda V} {H : Sequence ξ s T} 
variable {d₀ d₁ : Groups V}

variable {p₀ : V → Option (Cut V)} {u d₂ : V → V}

variable {R₀ γ : ℕ} {patch : FastLDMI.Small.Patch V (V ⊕ V) K}
  {rows : Axis (V ⊕ V)} {shop : Issue V K} {z₀ : Product V K}


open Pulse
variable [DecidableEq K]

def rate (a κ γ n : ℕ) := a+coefficient κ n+800+5*γ

theorem charged (h : 10*s ≤ R₀*s) (d : ℕ) :
    issueFee a n R₀ s+1+runFee n m κ γ s d ≤ Tiny.bill (rate a κ γ n) n m R₀ s d := by
  have f := fee_bound (κ:=κ) (n:=n) h
  have y := Nat.le_mul_of_pos_right ((n+1)^2) (Numeric.Dispatch.root_pos (R₀*s))
  have t := Nat.zero_le (γ*(n+1)^2*Numeric.Dispatch.root (R₀*s))
  have u := Nat.zero_le ((a+coefficient κ n+800)*n*m*d)
  unfold issueFee runFee Tiny.cap Tiny.bill rate
  linarith [Nat.zero_le n,Nat.zero_le (n*n)]

def edit (alg : Algorithm V K) (patch : FastLDMI.Small.Patch V (V ⊕ V) K)
    (v : Axis V) (rows : Axis (V ⊕ V)) (shop : Issue V K) : Tiny.Edit V K :=
  fun s Y x D J σ p q => do
    let z ← shop s Y x σ
    run alg patch v rows s Y D J σ p q z

theorem serves (svc : Gliding.Weak.Service n κ alg)
    (localSvc : FastLDMI.Small.Service n m 4 γ patch)
    (v : Axis V) (rows : Axis (V ⊕ V)) (v₀ : v.len ≤ n) (m₀ : m^2 ≤ 4*n)
    (r₁ : 100*(depth n+1) ≤ R₀) (supply : Issues shop m s R₀ n a) :
    Tiny.Serves (edit alg patch v rows shop) s R₀ (rate a κ γ n) n m := by
  intro P Q Y x L D J q
  have d : 100*s ≤ R₀*s := Nat.mul_le_mul_right s (by omega)
  have j := q.height
  have l : m ≤ m^2 := Nat.le_self_pow (by decide : 2≠0) _
  have w : 10*s ≤ n := by omega
  unfold edit
  refine Ensures.mono ?_ (charged (by omega) _)
  refine (supply q).then_do ?_
  exact fun _ z => run_ok svc localSvc v rows v₀ m₀ r₁ w q.room z
end
end FastLDMI.Tier.Balance
