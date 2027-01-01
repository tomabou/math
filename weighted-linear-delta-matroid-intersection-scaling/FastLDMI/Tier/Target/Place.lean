import FastLDMI.Tier.Target.Queue

/-! # Metered prefix construction for one owner -/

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

def prefixCode (v : Axis V) (h : V) (S : Finset V) (D : List (V × V)) :=
  roll v.indices (fun j => do
    let z ← Pulse.bit S j
    Pulse.join z j) D (fun u l => do
      let z ← Pulse.fst u
      let j ← Pulse.snd u
      test z (fun _ => do
        let o ← Pulse.join h j
        Pulse.cons o l) (fun _ => ref l))

theorem prefixCode_val (v : Axis V) (Φ : V → Finset V) (h : V) (D : List (V × V)) :
    (prefixCode v h (Φ h) D).val = group v Φ h ++ D := by
  rw [prefixCode,roll_val,group,collect_val]
  simp only [bind_val,Pulse.bit,Pulse.join,Pulse.fst,Pulse.snd,test_val,Pulse.cons,ref_val,decide_eq_true_eq]
  generalize v.indices = l
  induction l with
  | nil => rfl
  | cons i l ih =>
    by_cases a : i ∈ Φ h <;> simp [ih,a]

theorem prefixCode_time (v : Axis V) (h : V) (S : Finset V) (D : List (V × V)) :
    (prefixCode v h S D).time ≤ 3+v.len*32 := by
  unfold prefixCode
  refine roll_le (n:=8) (m:=18) _ _ _ (fun _ => le_rfl) ?_
  intro u l
  simp only [bind_time,Pulse.fst,Pulse.snd,test_time,Pulse.join,Pulse.cons,ref_time]
  split <;> decide

def tally (v : Axis V) (S : Finset V) := Pulse.countOn v S fun _ => ref true

theorem tally_val (v : Axis V) (S : Finset V) : (tally v S).val = S.card := by
  simp [tally,countOn_val]

theorem tally_time (v : Axis V) (S : Finset V) : (tally v S).time ≤ 3+v.len*21 :=
  countOn_le v S (n:=1) (fun _ => le_rfl)

def place (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) (h : V) (r : Layout V) := do
  let a ← ref r.a
  let b ← ref r.b
  let c ← ref r.c
  let l ← ref r.len
  let S ← Pulse.read Φ h
  let d ← tally v S
  let t ← plus d l
  let x ← le t d₀
  test x (fun _ => do
    let z ← prefixCode v h S a
    ref (Layout.mk z b c t)) (fun _ => do
    let y ← le l d₀
    test y (fun _ => do
      let z ← prefixCode v h S b
      ref (Layout.mk a z c t)) (fun _ => do
      let z ← prefixCode v h S c
      ref (Layout.mk a b z t)))

theorem place_val (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) (h : V) (r : Layout V) :
    (place v Φ d₀ h r).val = Layout.push d₀ (group v Φ h) r := by
  simp only [place,bind_val,ref_val,Pulse.read,tally_val,plus,Pulse.le,test_val,
    decide_eq_true_eq,prefixCode_val,Layout.push,group_length]

theorem place_time (v : Axis V) (Φ : V → Finset V) (d₀ : ℕ) (h : V) (r : Layout V) :
    (place v Φ d₀ h r).time ≤ 48+v.len*53 := by
  have a := prefixCode_time v h (Φ h) r.a
  have b := prefixCode_time v h (Φ h) r.b
  have c := prefixCode_time v h (Φ h) r.c
  have d := tally_time v (Φ h)
  simp only [place,bind_time,bind_val,ref_time,ref_val,Pulse.read,plus,Pulse.le,test_time]
  split_ifs <;> omega
end
end FastLDMI.Tier.Target
