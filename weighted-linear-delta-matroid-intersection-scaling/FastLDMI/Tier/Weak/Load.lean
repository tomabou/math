import FastLDMI.Tier.Weak.Answer

/-! # Charged initialization of the temporary singleton contacts -/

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

variable {σ τ : V → V}

variable {F G E : Matrix V V K}


open Pulse

def loadQ (v : Axis V) (t : Finset V) (q p : V → ℤ) (b : ℕ) := do
  let z ← scalar .ofNat b
  tab v fun i => do
    let a ← bit t i
    test a (fun _ => do
      let y ← Pulse.read p i
      intAdd y z) (fun _ => Pulse.read q i)

theorem loadQ_val (v : Axis V) (σ : V → V) (q p : V → ℤ) (b : ℕ) :
    (loadQ v (singles σ) q p b).val = prices σ q p b := by
  ext i
  simp [loadQ,Pulse.scalar,Unary.apply,tab_val,test_val,bit,Pulse.read,intAdd,prices]

theorem loadQ_time (v : Axis V) (t : Finset V) (q p : V → ℤ) (b : ℕ) :
    (loadQ v t q p b).time ≤ 8+v.len*17 := by
  simp only [loadQ,bind_time,Pulse.scalar,ref_time]
  refine le_trans (Nat.add_le_add_left (tab_le v (n:=13) ?_) 4) ?_
  · intro i
    simp only [bind_time,bit,test_time,Pulse.read,intAdd]
    split <;> decide
  omega

def loadX (v : Axis V) (X F : Matrix V V K) := fill v v fun i j => do
  let f ← Pulse.cell F i j
  let g ← Pulse.cell F j i
  let b ← Pulse.cell X i j
  let u ← fsub f g
  fadd u b

theorem loadX_val (v : Axis V) (X F : Matrix V V K) :
    (loadX v X F).val = splice F + X := rfl

theorem loadX_time (v : Axis V) (X F : Matrix V V K) :
    (loadX v X F).time ≤ 6+v.len*(8+v.len*35) :=
  fill_time v v (n:=31) (fun _ _ => le_rfl)

def load (v : Axis V) (t : Finset V) (x : Store V K) (p : V → ℤ) (F : Matrix V V K) (b : ℕ) := do
  let q ← ref x.q
  let X ← ref x.B
  let m ← ref x.m
  let n ← ref x.nodes
  let q' ← loadQ v t q p b
  let X' ← loadX v X F
  let y ← ref (Bed.mk m q' X')
  ref (Store.mk y n)

theorem load_val (v : Axis V) (σ : V → V) (x : Store V K) (p : V → ℤ) (F : Matrix V V K) (b : ℕ) :
    (load v (singles σ) x p F b).val = attach σ x p F b := by
  simp only [load,bind_val,ref_val,loadQ_val,loadX_val]; rfl

theorem load_time (v : Axis V) (t : Finset V) (x : Store V K) (p : V → ℤ) (F : Matrix V V K) (b : ℕ) :
    (load v t x p F b).time ≤ 27+v.len*17+v.len*(8+v.len*35) := by
  simp only [load,bind_time,ref_time,ref_val]
  have a := loadQ_time v t x.q p b
  have d := loadX_time v x.B F;omega

end
end FastLDMI.Tier.Weak
