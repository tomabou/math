import FastLDMI.Tier.Balance.Leaf

/-! # High-level metered balanced restoration program -/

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


open Pulse
variable [DecidableEq K]

def solve (alg : Algorithm V K) (v : Axis V) (σ : V → V) (owner : V → Option V)
    (g τ : V → V) (T : Agenda V) (X : Matrix V V K) (s : ℕ) (w : Tiny.Work V K) :
    ℕ → Groups V → Pulse (Tiny.Work V K)
  | 0,d => do
    let _ ← ref 0
    let e ← words v d
    let k ← ref d.key
    Target.restoreAll alg v σ owner k e X s w
  | k+1,d => do
    let _ ← minus (k+1) 1
    let o ← dispatch v g T d
    let h ← Pulse.fst o
    let r ← Pulse.snd o
    let w' ← solve alg v σ owner g τ T X s w k h
    let e ← words v d
    let i ← ref h.key
    let j ← ref d.key
    Target.level alg v σ owner i j τ r e X s w'

def debit (k s : ℕ) : ℤ := (68*k+6)*s

theorem debit_more (k s : ℕ) : debit (k+1) s = debit k s + 68*s := by
  unfold debit; push_cast; ring

def baseFee (n κ s : ℕ) := 2+(13+n*18+1+(2+Target.restoreFee n κ s))

def bodyFee (n κ s : ℕ) := 6+(400*(n+1)^2+1+(3+(3+(1+(13+n*18+1+(2+(2+Target.levelFee n κ s)))))))

def solveFee (n κ s k : ℕ) := baseFee n κ s + k*bodyFee n κ s

private theorem base_pay (u : v.len ≤ n) :
    2+(13+v.len*18+1+(2+Target.restoreFee n κ s)) ≤ solveFee n κ s 0 := by
  unfold solveFee baseFee;omega

private theorem body_pay (u : v.len ≤ n) :
    5+1+(400*(n+1)^2+1+(2+1+(2+1+(solveFee n κ s a+1+
      (13+v.len*18+1+(2+(2+Target.levelFee n κ s))))))) ≤ solveFee n κ s (a+1) := by
  unfold solveFee
  rw [Nat.add_mul a 1 _,one_mul]
  unfold bodyFee
  omega

structure Inputs (H : Sequence ξ s T) (v : Axis V) (n : ℕ) (τ : V → V) : Prop where
  size : v.len ≤ n
  length : T.choices.length ≤ 3*n
  wide : 10*s ≤ n
  room : Tiny.seats ξ.mate
  slots : Shuttle ξ.mate τ
  slack : Budgeted ξ s

theorem solve_ok (svc : Gliding.Weak.Service n κ alg)
    (y : Inputs H v n τ) (z : Correct H d₀) (a : Small ξ.low.m d₀.key b)
    (w : Bottom ξ m (δ+debit b s) w₀) (u : 0 ≤ δ) :
    (solve alg v ξ.mate ξ.bank.owner ξ.low.m τ T ξ.reads s w₀ b d₀).Ensures
      (fun w => Ready ξ m δ (H.jobs d₀) w 0) (solveFee n κ s b) := by
  induction b generalizing d₀ δ with
  | zero =>
    rw [solve]
    refine Ensures.mono ?_ (base_pay y.size)
    refine Pulse.local_read ?_
    refine Pulse.fixed (words_val ..) (words_time ..) ?_
    refine Pulse.local_read ?_
    rw [show debit 0 s = 6*(s:ℤ) by simp [debit]] at w
    have d := Target.restoreAll_ok svc v y.size z.sound z.frame y.room
      (leaf_ready z a w) (by omega) (by have := y.wide;omega)
    rwa [add_sub_cancel_right] at d
  | succ b ih =>
    rw [solve]
    refine Ensures.mono ?_ (body_pay y.size)
    refine Pulse.fixed (p:=minus _ _) rfl le_rfl ?_
    refine (dispatch_ok v y.size y.length z a).then_do ?_
    rintro o ⟨z',a',h⟩
    refine Pulse.fixed (p:=Pulse.fst _) rfl le_rfl ?_
    refine Pulse.fixed (p:=Pulse.snd _) rfl le_rfl ?_
    rw [show δ+debit (b+1) s = δ+68*(s:ℤ)+debit b s by rw [debit_more]; abel] at w
    refine (ih z' a' w (by omega)).then_do ?_
    intro w₁ d
    refine Pulse.fixed (words_val ..) (words_time ..) ?_
    refine Pulse.local_read (Pulse.local_read ?_)
    have t := Target.level_ok svc v y.size h z.frame y.room y.slots y.slack d (by omega) y.wide
    rwa [add_sub_cancel_right] at t
end
end FastLDMI.Tier.Balance
