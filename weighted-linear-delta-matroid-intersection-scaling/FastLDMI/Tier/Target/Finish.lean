import FastLDMI.Tier.Target.Settle

/-! # One complete parallel recursion level with both families of tests -/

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

variable {Φ : V → Finset V}

variable {r₀ : Layout V} {d₀ : ℕ}


open Pulse
variable [DecidableEq K]

def restoreAll (alg : Algorithm V K) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Words V) (X : Matrix V V K) (b : ℕ) (w : Tiny.Work V K) := do
  let o ← prepare v σ g η X
  let a ← Pulse.fst o
  let l ← Pulse.snd o
  payAll alg v σ owner g η b l a w

def restoreFee (n κ b : ℕ) := 200*(n+1)^2+1+(2+1+(2+1+payFee n κ b))

theorem restoreAll_ok (svc : Gliding.Weak.Service n κ alg) (v : Axis V) (v₀ : v.len ≤ n)
    (z : Sound ξ s α) (f : Frame ξ α η) (y : Tiny.seats ξ.mate)
    (d : Ready ξ m δ α w₀ b) (e : (6:ℤ)*b ≤ δ) (a : b ≤ n) :
    (restoreAll alg v ξ.mate ξ.bank.owner α.key η ξ.reads b w₀).Ensures
      (fun w => Ready ξ m (δ-6*b) α w 0) (restoreFee n κ b) := by
  unfold restoreAll restoreFee
  refine (prepare_ok v v₀ f y).then_do ?_
  rintro o ⟨p,k⟩
  refine Pulse.fixed (p:=Pulse.fst _) rfl le_rfl ?_
  refine Pulse.fixed (p:=Pulse.snd _) rfl le_rfl ?_
  exact payAll_ok svc v v₀ z f k p d e a

def width (s : ℕ) := do
  let a ← plus s s
  let b ← plus a a
  let c ← plus b b
  plus c a

theorem width_val (s : ℕ) : (width s).val = 10*s := by
  simp only [width,bind_val,plus]; omega

theorem width_time (s : ℕ) : (width s).time ≤ 15 := le_rfl

def level (alg : Algorithm V K) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g k τ : V → V) (ρ : RestorePrice.Move V) (η : Words V)
    (X : Matrix V V K) (s : ℕ) (w : Tiny.Work V K) := do
  let b ← width s
  let w' ← RestorePrice.contact alg v w σ owner g k τ ρ s
  restoreAll alg v σ owner k η X b w'

def levelFee (n κ s : ℕ) := 15+1+(contactFee n κ s+1+restoreFee n κ (10*s))

theorem level_ok (svc : Gliding.Weak.Service n κ alg) (v : Axis V) (v₀ : v.len ≤ n)
    (z : RestorePrice.Branch ξ s α β ρ) (f : Frame ξ α η) (y : Tiny.seats ξ.mate)
    (u : Shuttle ξ.mate τ) (r : Budgeted ξ s) (d : Ready ξ m δ β w₀ 0)
    (e : (68:ℤ)*s ≤ δ) (a : 10*s ≤ n) :
    (level alg v ξ.mate ξ.bank.owner β.key α.key τ ρ η ξ.reads s w₀).Ensures
      (fun w => Ready ξ m (δ-68*s) α w 0) (levelFee n κ s) := by
  unfold level levelFee
  refine Pulse.fixed (width_val ..) (width_time ..) ?_
  refine (contact_ok svc v v₀ z u r d (by omega) (by omega)).then_do ?_
  intro w₁ d₁
  have t : (↑(10*s) : ℤ) = 10*s := by omega
  rw [←t] at d₁
  rw [show δ-68*(s:ℤ) = δ-8*s-6*↑(10*s) by omega]
  exact restoreAll_ok svc v v₀ z.upper f y d₁ (by omega) a
end
end FastLDMI.Tier.Target
