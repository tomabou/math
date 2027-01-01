import FastLDMI.Tier.Balance.Count

/-! # Building the size table for one candidate cut -/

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

def total (v : Axis V) (g k : V → V) := do
  let S ← screen v g false
  histogram v k S

theorem total_val (v : Axis V) (g k : V → V) : (total v g k).val = mass g k := by
  funext h
  simp only [total,bind_val,screen_neg,histogram_val]; rfl

theorem total_time (v : Axis V) (g k : V → V) :
    (total v g k).time ≤ 13+v.len*49 := by
  have h := screen_time v g false
  have y := histogram_time v k (screen v g false).val
  simp only [total,bind_time]; omega

def examine (v : Axis V) (g f : V → V) (h i : V) := do
  let j ← Pulse.read g i
  let b ← equal v j i
  test b (fun _ => eqTag v f i h) (fun _ => ref false)

theorem examine_time (v : Axis V) (g f : V → V) (h i : V) :
    (examine v g f h i).time ≤ 21 := by
  simp only [examine,bind_time,Pulse.read,equal,test_time,eqTag_time,ref_time]
  split <;> decide

def candidate (v : Axis V) (g k : V → V) (e : Cut V) := do
  let h ← ref e.head
  let r ← ref e.tick
  let f ← ref r.key
  let S ← Pulse.mask v (examine v g f h)
  histogram v k S

theorem candidate_val (v : Axis V) (g k : V → V) (e : Cut V) (h : V) :
    (candidate v g k e).val h = weight g k h e.tick.key e.head := by
  simp only [candidate,bind_val,ref_val,histogram_val,weight]
  congr 1
  ext i
  simp only [mem_filter,mask_val,Axis.mem_bits,examine,bind_val,Pulse.read,equal,
    test_val,decide_eq_true_eq,eqTag_val,ref_val,in_part]
  split <;> simp_all [and_comm,and_left_comm,and_assoc]

theorem candidate_time (v : Axis V) (g k : V → V) (e : Cut V) :
    (candidate v g k e).time ≤ 19+v.len*59 := by
  have a := mask_le v (examine_time v g e.tick.key e.head)
  have b := histogram_time v k (Pulse.mask v (examine v g e.tick.key e.head)).val
  simp only [candidate,bind_time,ref_time,ref_val]; omega

def fairCode (m a : ℕ) := do
  let t ← lt 1 m
  test t (fun _ => do
    let x ← plus a a
    let y ← plus a x
    let z ← Pulse.le m y
    test z (fun _ => do
      let r ← plus m m
      Pulse.le y r) (fun _ => ref false)) (fun _ => ref false)

theorem fairCode_val (m a : ℕ) : (fairCode m a).val ↔ fair m a := by
  simp only [fairCode,bind_val,lt,test_val,decide_eq_true_eq,plus,Pulse.le,ref_val,fair]
  split_ifs
  · rw [decide_eq_true_eq]; constructor <;> intro u <;> omega
  · refine ⟨False.elim,?_⟩
    rintro ⟨r,t,w⟩; omega
  refine ⟨False.elim,?_⟩
  rintro ⟨r,t,w⟩; omega

theorem fairCode_time (m a : ℕ) : (fairCode m a).time ≤ 27 := by
  simp only [fairCode,bind_time,lt,test_time,plus,Pulse.le,ref_time]
  split_ifs <;> decide
end
end FastLDMI.Tier.Balance
