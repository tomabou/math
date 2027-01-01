import FastLDMI.Tier.Weak.Combine

/-! # Charged parity masks and delayed actions -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}


open Pulse

def color (r : Axis V) (q : V → ℤ) (t : Finset V) (odd : Bool) :=
  mask r fun i => do
    let z ← bit t i
    test z (fun _ => do
      let p ← Pulse.read q i
      let b ← parity p
      test odd (fun _ => ref b) (fun _ => Pulse.xor b true)) (fun _ => ref false)

theorem color_value (r : Axis V) (q : V → ℤ) (t : Finset V) (odd : Bool) :
    (color r q t odd).val = group q t (if odd then 1 else 0) := by
  ext i
  cases odd <;> by_cases v : i ∈ t <;>
    simp [color,mask_val,Axis.mem_bits,bit,test_val,Pulse.read,parity_val,Pulse.xor,v]

theorem color_time (r : Axis V) (q : V → ℤ) (t : Finset V) (odd : Bool) :
    (color r q t odd).time ≤ 4+r.len*40 := by
  apply mask_le (n:=36)
  intro i
  simp only [bind_time,bind_val,bit,test_time,Pulse.read,parity_time,ref_time,Pulse.xor]
  split_ifs <;> decide

def Applies (f : Action V K) (A : Matrix V V K) (d : ℕ) :=
  ∀ E, (f E).Ensures (· = E*A⁻¹) d

def compose (f u : Action V K) : Action V K := fun E => do
  let v ← f E
  u v

theorem Applies.compose_ok (v : Applies f A a) (z : Applies u B b) :
    Applies (compose f u) (B*A) (a+1+b) := by
  intro E
  rw [Matrix.mul_inv_rev,←Matrix.mul_assoc]
  exact Pulse.fixed (v E).1 (v E).2 (z _)

theorem Applies.mono (v : Applies f A a) (z : a ≤ b) : Applies f A b :=
  fun E => (v E).mono z

def Transport (m : ℕ) (δ : ℤ) (P : Book V K) (Y : Bin V K)
    (x : Store V K) (L : Polar.Change V K) (g : V → V)
    (t : Finset V) (p : V → ℤ) (b a : ℕ) (o : Store V K × Action V K) :=
  Normal m Y All o.1 ∧ Clear Y All o.1 (δ-2*b) ∧ Place o.1 g ∧
  ∃ M A, Cache P Y All o.1 M ∧ Travel P x o.1 L M g t p b A ∧ Applies o.2 A a

end
end FastLDMI.Tier.Weak
