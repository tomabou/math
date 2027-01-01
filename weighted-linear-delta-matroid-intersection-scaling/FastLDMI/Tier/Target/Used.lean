import FastLDMI.Tier.Target.Step

/-! # Marking all active owners in one pass over the old reading table -/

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
variable [DecidableEq K]

def flagAt (v : Axis V) (σ g : V → V) (X : Matrix V V K) (h i : V) := do
  let j ← Pulse.read σ i
  let a ← equal v j i
  test a (fun _ => ref none) (fun _ => do
    let x ← Pulse.cell X h i
    let z ← fzero x
    test z (fun _ => ref none) (fun _ => do
      let k ← Pulse.read g i
      ref (some k)))

def setFlag (o : Option V) (x : V → Bool) :=
  Pulse.cases o (fun _ => ref x) (fun k => Pulse.put x k true)

def used (v : Axis V) (σ g : V → V) (X : Matrix V V K) (h : V) := do
  let x ← tab v (fun _ => ref false)
  roll v.indices (flagAt v σ g X h) x setFlag

theorem flagAt_val (v : Axis V) (σ g : V → V) (X : Matrix V V K) (h i j : V) :
    (flagAt v σ g X h i).val = some j ↔ σ i ≠ i ∧ X h i ≠ 0 ∧ g i = j := by
  simp only [flagAt,bind_val,Pulse.read,cell_val,fzero,equal,test_val,decide_eq_true_eq,ref_val]
  split_ifs <;> simp_all

theorem setFlag_val (o : Option V) (x : V → Bool) (j : V) :
    (setFlag o x).val j ↔ o = some j ∨ x j := by
  cases o with
  | none => simp [setFlag,Pulse.cases]
  | some k =>
    by_cases t : k = j
    · subst k; simp [setFlag,Pulse.cases,Pulse.put]
    simp [setFlag,Pulse.cases,Pulse.put,Function.update_of_ne (Ne.symm t),t]

theorem used_val (v : Axis V) (σ g : V → V) (X : Matrix V V K) (h j : V) :
    (used v σ g X h).val j ↔ ∃ i, σ i ≠ i ∧ X h i ≠ 0 ∧ g i = j := by
  have e (l : List V) :
      (roll l (flagAt v σ g X h) (fun _ => false) setFlag).val j ↔
        ∃ i ∈ l, σ i ≠ i ∧ X h i ≠ 0 ∧ g i = j := by
    induction l with
    | nil => simp [roll]
    | cons i l ih =>
      change (setFlag _ (roll l _ (fun _ => false) setFlag).val).val j ↔ _
      simp only [setFlag_val,flagAt_val,ih,List.mem_cons,or_and_right,exists_or]
      simp
  simpa only [v.contains,true_and] using e v.indices

theorem flagAt_time (v : Axis V) (σ g : V → V) (X : Matrix V V K) (h i : V) :
    (flagAt v σ g X h i).time ≤ 30 := by
  simp only [flagAt,bind_time,Pulse.read,cell_time,fzero,equal,test_time,ref_time]
  split_ifs <;> decide

theorem setFlag_time (o : Option V) (x : V → Bool) : (setFlag o x).time ≤ 7 := by
  cases o <;> simp only [setFlag,Pulse.cases,Pulse.put,ref_time] <;> decide

theorem used_time (v : Axis V) (σ g : V → V) (X : Matrix V V K) (h : V) :
    (used v σ g X h).time ≤ 8+v.len*48 := by
  have e := tab_le v (p:=fun _ => ref false) (n:=1) (fun _ => le_rfl)
  have y := roll_le v.indices (tab v (fun _ => ref false)).val setFlag
    (flagAt_time v σ g X h) setFlag_time
  change _ ≤ 3+v.len*(30+7+6) at y
  simp only [used,bind_time]; omega
end
end FastLDMI.Tier.Target
