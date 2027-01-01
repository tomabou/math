import FastLDMI.Global.Press.Degrees

/-! # Trimming the pure response in its exact two-grade window -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Press
open Finder Finder.Heavy Finder.Shadow Pulse Delivery
noncomputable section

variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U] [DecidableEq K]
    {v : Axis V} {e : Axis U} {s : Slots V} {B : Matrix V V K}
    {m : Heavy.Machine V K} {u : Record V K} {q : V → ℤ} {a l : ℤ}
    {η f g : V → K} {k h p i j : V} {r : U} {γ n L : ℕ} {S : Finset ℕ}
    {δ : Bool} {x y : U → K} {w : Heavy.Band V K} {src : (V → K) → ℕ → K}
variable {D : Layout V U} (d : Placed D m) (o : Heavy.Core k p s f h u m src γ)
    (c : Heavy.Issued k s B f h q a u m γ)

def select (p q l : ℤ) (z : K) := do
  let k ← intAdd l l
  let a ← intAdd p k
  let h ← intLT p q
  let b ← intLE q a
  let t ← both h b
  test t (fun _ => ref z) (fun _ => ref 0)

theorem select_val (p q l : ℤ) (z : K) :
    (select p q l z).val = if p < q ∧ q ≤ p+2*l then z else 0 := by
  simp [select,test_val,both_val,intAdd,intLE,intLT,two_mul]

theorem select_le (p q l : ℤ) (z : K) : (select p q l z).time ≤ 23 := by
  simp only [select,bind_time,both,test_time,ref_time,ite_self,intAdd,intLE,intLT]
  decide

def calculate (v : Axis V) (k : V) (m : Heavy.Machine V K)
    (l : ℤ) (g : V → K) (o : Signal V K) :=
  tab v fun i => do
    let p ← ref m.price
    let a ← Pulse.read p k
    let b ← Pulse.read p i
    let z ← sense v m o g i
    select a b l z

def normalize (v : Axis V) (k : V) (m : Heavy.Machine V K)
    (l : ℤ) (g : V → K) := do
  let u ← ref m.up
  let o ← u g
  calculate v k m l g o

include o in
theorem normalize_val (v : Axis V) (l : ℤ) (g : V → K) :
    (normalize v k m l g).val = trim k m.price l (baseRow k p u f g) := by
  ext i
  simp only [normalize,calculate,bind_val,ref_val,tab_val,Pulse.read,select_val,sense_val o,trim]

theorem calculate_le (v : Axis V) (k : V) (m : Heavy.Machine V K)
    (l : ℤ) (g : V → K) (z : Signal V K) :
    (calculate v k m l g z).time ≤
    4+v.len*(70 + m.special.length*12 + m.bands.length*24 + 4) := by
  apply tab_le
  intro i
  simp only [bind_time,ref_time,ref_val,Pulse.read]
  have := sense_le v m z g i
  have := select_le (m.price k) (m.price i) l (sense v m z g i).val
  omega

include o in
theorem normalize_le (v : Axis V) (l : ℤ) (g : V → K) :
    (normalize v k m l g).time ≤ (v.len+1)*(100+40*γ*side s h) := by
  simp only [normalize,bind_time,ref_time,ref_val]
  have b := calculate_le v k m l g (m.up g).val
  have j := (o.explicit g).2
  have r : 70 + m.special.length*12 + m.bands.length*24 + 4 ≤ 100+40*γ*side s h := by
    have := o.width
    have := o.sources
    rw [mul_assoc]
    omega
  have q := b.trans (Nat.add_le_add_left (Nat.mul_le_mul_left v.len r) _)
  rw [add_mul,one_mul]
  have : γ*side s h ≤ 100+40*γ*side s h-10 := by rw [mul_assoc];omega
  omega

end
end FastLDMI.Global.Press
