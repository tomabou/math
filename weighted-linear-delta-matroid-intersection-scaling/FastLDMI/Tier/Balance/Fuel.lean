import FastLDMI.Tier.Balance.Recurse

/-! # Computing a safe recursion depth with a bounded doubling loop -/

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

def countStep (n : ℕ) (p : ℕ × ℕ) (_ : V) := do
  let a ← Pulse.fst p
  let b ← plus a a
  let w ← Pulse.le b n
  test w (fun _ => do
    let t ← Pulse.snd p
    let z ← plus t 1
    Pulse.join b z) (fun _ => ref p)

theorem countStep_time (n : ℕ) (p : ℕ × ℕ) (i : V) :
    (countStep n p i).time ≤ 24 := by
  simp only [countStep,bind_time,Pulse.fst,Pulse.snd,plus,Pulse.le,test_time,Pulse.join,ref_time]
  split <;> decide

def fuel (v : Axis V) := do
  let n ← ref v.len
  let l ← ref v.indices
  let p ← Pulse.join 1 1
  let q ← walk (countStep n) p l
  let b ← Pulse.snd q
  plus b b

theorem count_same (n : ℕ) (l : List V) (r : List W) (w : l.length = r.length)
    (p : ℕ × ℕ) :
    l.foldl (fun q i => (countStep n q i).val) p =
      r.foldl (fun q _ => if 2*q.1 ≤ n then (2*q.1,q.2+1) else q) p := by
  induction l generalizing r p with
  | nil =>
    cases r
    · rfl
    simp at w
  | cons i l ih =>
    cases r
    · simp at w
    rename_i j r
    rw [List.foldl_cons,List.foldl_cons,ih r (by simpa using w)]
    simp only [countStep,bind_val,test_val,Pulse.fst,Pulse.snd,plus,Pulse.le,decide_eq_true_eq,
      Pulse.join,ref_val,two_mul]

theorem fuel_val (v : Axis V) : (fuel v).val = depth v.len := by
  have w := count_same v.len v.indices (List.finRange v.len) (by rw [List.length_finRange];rfl)
    (1,1)
  change _ = Numeric.Dynamic.Margin.counter v.len v.len at w
  simp only [fuel,bind_val,ref_val,Pulse.snd,plus,Pulse.join,walk_val,w,
    Numeric.Dynamic.Margin.counter_eq,depth,two_mul]

theorem fuel_time (v : Axis V) : (fuel v).time ≤ 19+v.len*31 := by
  have q := walk_le (countStep_time v.len) (1,1) v.indices
  change _ ≤ 3+v.len*(24+7) at q
  simp only [fuel,bind_time,ref_time,ref_val,Pulse.snd,plus,Pulse.join]; omega

theorem depth_mono (u : a ≤ b) : depth a ≤ depth b :=
  by
    unfold depth Scaling.bits
    by_cases t : a=0
    · simp [t]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      ((Nat.le_log2 (by omega : b ≠ 0)).mpr ((Nat.log2_self_le t).trans u)) _)
end
end FastLDMI.Tier.Balance
