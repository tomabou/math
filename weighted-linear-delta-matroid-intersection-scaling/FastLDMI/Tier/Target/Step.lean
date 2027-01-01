import FastLDMI.Tier.Target.Build

/-! # Each completed batch pays one weak movement and a quadratic setup -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Target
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



variable {η : Words V} {D₀ D₁ D₂ : List (V × V)} {σ₀ : Slots V}


open Pulse

def restore (alg : Algorithm V K) (v : Axis V) (w : Tiny.Work V K)
    (σ : V → V) (owner : V → Option V) (g : V → V) (η : Words V) (u : Slots V) (b : ℕ) := do
  let X ← ref w.extra
  let k ← tab v (stampCode g u)
  let p ← tab v (dueCode η u)
  let F ← Pulse.fill v v (formsCode v η g u X)
  WeakPrice.call alg v w σ owner k p F b

def moveFee (n κ b : ℕ) := callFee n κ b + 100*(n+1)^2

private theorem cash (h : v.len ≤ n) :
    2+(4+v.len*(12+4)+1+(4+v.len*(28+4)+1+(6+v.len*(8+v.len*(44+4))+1+
      callFee n κ b))) ≤ moveFee n κ b := by
  unfold moveFee
  linarith [Nat.mul_le_mul h h,Nat.zero_le (n^2),Nat.zero_le n]

theorem restore_ok (svc : Gliding.Weak.Service n κ alg) (v : Axis V) (v₀ : v.len ≤ n)
    (z : Batch ξ s α η D₀ σ₀) (d : Credit ξ m δ α b c w₀)
    (l : (2:ℤ)*b ≤ δ) (a : b ≤ n) :
    (restore alg v w₀ ξ.mate ξ.bank.owner α.key η σ₀ b).Ensures
      (Credit ξ m (δ-2*b) α b (fun i => c i ∨ Covers ξ α D₀ i)) (moveFee n κ b) := by
  obtain ⟨M,A,t,y,r⟩ := d
  have h := call_ok svc v v₀ t (z.permit t y) l a
  unfold restore
  refine Ensures.mono ?_ (cash v₀)
  refine Pulse.local_read ?_
  refine Pulse.fixed (stampCode_val ..) (tab_le v (stampCode_time _ _)) ?_
  refine Pulse.fixed (dueCode_val ..) (tab_le v (dueCode_time _ _)) ?_
  refine Pulse.fixed (formsCode_val ..) (fill_time v v (formsCode_time _ _ _ _ _)) ?_
  exact h.post (fun _ => z.next t y r)
end
end FastLDMI.Tier.Target
