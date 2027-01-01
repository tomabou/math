import FastLDMI.Tier.Target.Load

/-! # A metered batch including the actual assignment of synthetic slots -/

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

def settle (alg : Algorithm V K) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Words V) (b : ℕ) (l : List V) (D : List (V × V))
    (w : Tiny.Work V K) := do
  let u ← load v l D
  restore alg v w σ owner g η u b

def settleFee (n κ b : ℕ) := 10+n*25+moveFee n κ b

theorem settle_ok {l : List V} (svc : Gliding.Weak.Service n κ alg) (v : Axis V)
    (v₀ : v.len ≤ n) (z : Sound ξ s α) (f : Frame ξ α η) (y : Available ξ.mate l)
    (o : Whole ξ α D₀) (r : D₀.length ≤ (singles ξ.mate).card)
    (d : Credit ξ m δ α b c w₀) (e : (2:ℤ)*b ≤ δ) (a : b ≤ n) :
    (settle alg v ξ.mate ξ.bank.owner α.key η b l D₀ w₀).Ensures
      (Credit ξ m (δ-2*b) α b (fun i => c i ∨ Covers ξ α D₀ i)) (settleFee n κ b) := by
  have h := card_le_univ (singles ξ.mate)
  rw [←y.card,←v.length_eq] at h
  have j : Batch ξ s α η D₀ (load v l D₀).val := ⟨z,f,o,y.load v r⟩
  unfold settle
  refine Pulse.after_le (m:=moveFee n κ b) (load_time v l D₀) ?_ ?_
  · unfold settleFee; omega
  exact restore_ok svc v v₀ j d e a

def payAll (alg : Algorithm V K) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g : V → V) (η : Words V) (b : ℕ) (l : List V) (r : Layout V)
    (w : Tiny.Work V K) := do
  let A ← ref r.a
  let B ← ref r.b
  let C ← ref r.c
  let x ← settle alg v σ owner g η b l A w
  let y ← settle alg v σ owner g η b l B x
  settle alg v σ owner g η b l C y

def payFee (n κ b : ℕ) := 8+3*settleFee n κ b

theorem payAll_ok {l : List V} (svc : Gliding.Weak.Service n κ alg) (v : Axis V)
    (v₀ : v.len ≤ n) (z : Sound ξ s α) (f : Frame ξ α η) (y : Available ξ.mate l)
    (p : Plan ξ α r₀) (d : Ready ξ m δ α w₀ b) (e : (6:ℤ)*b ≤ δ) (a : b ≤ n) :
    (payAll alg v ξ.mate ξ.bank.owner α.key η b l r₀ w₀).Ensures
      (fun w => Ready ξ m (δ-6*b) α w 0) (payFee n κ b) := by
  let q := settleFee n κ b
  have h : 2+(2+(2+(q+1+(q+1+q)))) ≤ payFee n κ b := by unfold payFee q; omega
  unfold payAll
  refine Ensures.mono ?_ h
  refine Pulse.local_read (Pulse.local_read (Pulse.local_read ?_))
  refine (settle_ok svc v v₀ z f y p.first p.one (credit_start d) (by omega) a).then_do ?_
  intro w₁ d₁
  refine (settle_ok svc v v₀ z f y p.second p.two d₁ (by omega) a).then_do ?_
  intro w₂ d₂
  refine (settle_ok svc v v₀ z f y p.third p.three d₂ (by omega) a).post ?_
  intro w₃ d₃
  rw [show δ-6*(b:ℤ) = δ-2*b-2*b-2*b by omega]
  refine credit_finish d₃ ?_
  intro i
  rcases p.cover i with t|t|t
  · exact .inl (.inl (.inr t))
  · exact .inl (.inr t)
  exact .inr t
end
end FastLDMI.Tier.Target
