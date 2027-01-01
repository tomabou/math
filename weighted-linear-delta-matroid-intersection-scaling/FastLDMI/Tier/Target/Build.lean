import FastLDMI.Tier.Target.Credit

/-! # A column test costs one scalar read and a bounded number of lookups -/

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

def stampCode (g : V → V) (u : Slots V) (i : V) := do
  let o ← Pulse.read u i
  Pulse.cases o (fun _ => Pulse.read g i) Pulse.fst

def dueCode (η : Words V) (u : Slots V) (i : V) := do
  let o ← Pulse.read u i
  Pulse.cases o (fun _ => ref (0:ℤ)) (fun z => do
    let h ← Pulse.fst z
    let j ← Pulse.snd z
    let r ← ref η.rate
    let p ← Pulse.read r h
    let a ← Pulse.read p j
    intNeg a)

def formsCode (v : Axis V) (η : Words V) (g : V → V) (u : Slots V)
    (X : Matrix V V K) (i j : V) := do
  let o ← Pulse.read u i
  Pulse.cases o (fun _ => ref (0:K)) (fun z => do
    let h ← Pulse.fst z
    let t ← Pulse.snd z
    let k ← Pulse.read g j
    let a ← equal v h k
    test a (fun _ => do
      let r ← ref η.row
      let p ← Pulse.read r h
      let d ← Pulse.read p t
      Pulse.cell X d j) (fun _ => ref (0:K)))

theorem stampCode_val (v : Axis V) (g : V → V) (u : Slots V) :
    (tab v (stampCode g u)).val = stamp g u := by
  funext i
  simp only [tab_val,stampCode,bind_val,Pulse.read,Pulse.cases,stamp]
  cases u i <;> rfl

theorem dueCode_val (v : Axis V) (η : Words V) (u : Slots V) :
    (tab v (dueCode η u)).val = due η u := by
  funext i
  simp only [tab_val,dueCode,bind_val,Pulse.read,Pulse.cases,due]
  cases u i <;> rfl

theorem formsCode_val (v : Axis V) (η : Words V) (g : V → V) (u : Slots V)
    (X : Matrix V V K) : (Pulse.fill v v (formsCode v η g u X)).val = forms η g u X := by
  ext i j
  simp only [fill_val,of_apply,formsCode,bind_val,Pulse.read,Pulse.cases,forms]
  cases u i with
  | none => rfl
  | some o => simp only [bind_val,test_val,Pulse.fst,Pulse.snd,equal,decide_eq_true_eq,
      Pulse.read,cell_val,ref_val]

theorem stampCode_time (g : V → V) (u : Slots V) (i : V) :
    (stampCode g u i).time ≤ 12 := by
  simp only [stampCode,bind_time,Pulse.read,Pulse.cases]
  cases u i <;> simp only [Pulse.fst] <;> decide

theorem dueCode_time (η : Words V) (u : Slots V) (i : V) :
    (dueCode η u i).time ≤ 28 := by
  simp only [dueCode,bind_time,Pulse.read,Pulse.cases]
  cases u i <;> simp only [bind_time,ref_time,Pulse.fst,Pulse.snd,intNeg] <;> decide

theorem formsCode_time (v : Axis V) (η : Words V) (g : V → V) (u : Slots V)
    (X : Matrix V V K) (i j : V) : (formsCode v η g u X i j).time ≤ 44 := by
  simp only [formsCode,bind_time,Pulse.read,Pulse.cases]
  cases u i with
  | none => change 8 ≤ 44; decide
  | some o =>
    simp only [bind_time,Pulse.fst,Pulse.snd,Pulse.read,ref_time,equal,test_time,cell_time]
    split <;> decide
end
end FastLDMI.Tier.Target
