import FastLDMI.Tier.RestorePrice.Bound

/-! # Metered construction of the contact test data -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.RestorePrice
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak Weak WeakPrice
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

variable {s : ℕ} {α β : Jobs V K} {ρ : Move V}



open Pulse

def labelCode (g τ : V → V) (ρ : Move V) (i : V) := do
  let j ← Pulse.read τ i
  let d ← ref ρ.down
  let a ← Pulse.read d j
  test a (fun _ => do
    let f ← ref ρ.other
    let h ← Pulse.read f j
    Pulse.read g h) (fun _ => Pulse.read g i)

theorem labelCode_val (g τ : V → V) (ρ : Move V) (i : V) :
    (labelCode g τ ρ i).val = label g τ ρ i := by
  simp only [labelCode,bind_val,test_val,Pulse.read,ref_val,label]

theorem labelCode_time (g τ : V → V) (ρ : Move V) (i : V) :
    (labelCode g τ ρ i).time ≤ 23 := by
  simp only [labelCode,bind_time,test_time,Pulse.read,ref_time]
  split <;> decide

def quoteCode (τ : V → V) (q : V → ℤ) (i : V) := do
  let j ← Pulse.read τ i
  Pulse.read q j

theorem quoteCode_time (τ : V → V) (q : V → ℤ) (i : V) :
    (quoteCode τ q i).time ≤ 7 := le_rfl

def blockCode (v : Axis V) (k g τ : V → V) (ρ : Move V) (X : Matrix V V K) (i j : V) := do
  let h ← Pulse.read τ i
  let d ← ref ρ.down
  let a ← Pulse.read d h
  test a (fun _ => do
    let b ← Pulse.read k i
    let c ← Pulse.read g j
    let e ← equal v b c
    test e (fun _ => Pulse.cell X h j) (fun _ => ref (0:K))) (fun _ => ref (0:K))

theorem blockCode_time (v : Axis V) (k g τ : V → V) (ρ : Move V) (X : Matrix V V K) (i j : V) :
    (blockCode v k g τ ρ X i j).time ≤ 35 := by
  simp only [blockCode,bind_time,test_time,Pulse.read,ref_time,equal,cell_time]
  split_ifs <;> decide

theorem blockCode_val (v : Axis V) (g τ : V → V) (ρ : Move V) (X : Matrix V V K) :
    (Pulse.fill v v (blockCode v (label g τ ρ) g τ ρ X)).val = blockRows g τ ρ X := by
  ext i j
  simp only [fill_val,of_apply,blockCode,bind_val,test_val,ref_val,Pulse.read,equal,
    decide_eq_true_eq,cell_val,blockRows]
  split_ifs <;> tauto

def assemble (v : Axis V) (g τ : V → V) (ρ : Move V) (q : V → ℤ) (X : Matrix V V K) := do
  let k ← tab v (labelCode g τ ρ)
  let p ← tab v (quoteCode τ q)
  let F ← Pulse.fill v v (blockCode v k g τ ρ X)
  let r ← Pulse.join p F
  Pulse.join k r

theorem assemble_val (v : Axis V) (g τ : V → V) (ρ : Move V) (q : V → ℤ) (X : Matrix V V K) :
    (assemble v g τ ρ q X).val = (label g τ ρ,quote τ q,blockRows g τ ρ X) := by
  have a : (tab v (labelCode g τ ρ)).val = label g τ ρ := by
    funext i; exact labelCode_val g τ ρ i
  simp only [assemble,bind_val,a,blockCode_val]; rfl

theorem assemble_time (v : Axis V) (g τ : V → V) (ρ : Move V) (q : V → ℤ) (X : Matrix V V K)
    (h : v.len ≤ n) : (assemble v g τ ρ q X).time ≤ 100*(n+1)^2 := by
  have a := tab_le v (labelCode_time g τ ρ)
  have b := tab_le v (quoteCode_time τ q)
  have d := fill_time v v (blockCode_time v (tab v (labelCode g τ ρ)).val g τ ρ X)
  simp only [assemble,bind_time,Pulse.join]
  linarith [Nat.mul_le_mul h h,Nat.zero_le (n*n)]
end
end FastLDMI.Tier.RestorePrice
