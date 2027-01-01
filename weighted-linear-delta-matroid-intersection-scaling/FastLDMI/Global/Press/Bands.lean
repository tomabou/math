import FastLDMI.Global.Press.Index

/-! # Compiling all source ranges, keys, and coefficients -/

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

def coeff (e : Axis U) (D : Layout V U) (δ : Bool) (w : Heavy.Band V K) :=
  tab e fun r => do
    let i ← Pulse.read D.localAt r
    let b ← ref w.coeff
    let u ← Pulse.read b i
    test δ (fun _ => fneg u) (fun _ => ref u)

def band (e : Axis U) (D : Layout V U) (δ : Bool) (w : Heavy.Band V K) := do
  let u ← ref w.priority
  let a ← ref w.lo
  let b ← ref w.hi
  let c ← ref w.bucket
  let d ← ref w.key
  let g ← plus d 1
  let z ← coeff e D δ w
  ref (⟨u,a,b,c,g,z⟩ : Heavy.Band U K)

theorem band_val (e : Axis U) (D : Layout V U) (δ : Bool) (w : Heavy.Band V K) :
    (band e D δ w).val = extend D δ w := by cases δ <;> rfl

theorem band_le (e : Axis U) (D : Layout V U) (δ : Bool) (w : Heavy.Band V K) :
    (band e D δ w).time ≤ 20+e.len*18 := by
  have h : (coeff e D δ w).time ≤ 4+e.len*18 := by
    apply tab_le (n:=14)
    intro i;cases δ <;> exact of_decide_eq_true rfl
  simp only [band,bind_time,ref_time,plus]
  omega

def pivot (e : Axis U) (D : Layout V U) (a l : ℤ) (η : V → K) (δ : Bool) := do
  let l' ← intAdd l l
  let b ← intAdd a l'
  let z ← tab e fun r => do
    let i ← Pulse.read D.localAt r
    let u ← Pulse.read η i
    test δ (fun _ => ref u) (fun _ => fneg u)
  let p ← ref false
  let u ← ref 1
  let q ← ref 0
  ref (⟨p,a,b,u,q,z⟩ : Heavy.Band U K)

theorem pivot_val (e : Axis U) (D : Layout V U) (a l : ℤ) (η : V → K) (δ : Bool) :
    (pivot e D a l η δ).val = extra D a l η δ := by
  cases δ <;> simp [pivot,extra,tab_val,test_val,Pulse.read,intAdd,sign,fneg,two_mul]

theorem pivot_le (e : Axis U) (D : Layout V U) (a l : ℤ) (η : V → K) (δ : Bool) :
    (pivot e D a l η δ).time ≤ 20+e.len*16 := by
  have r := tab_le (n:=12) e (p:=fun r => do
    let i ← Pulse.read D.localAt r
    let u ← Pulse.read η i
    test δ (fun _ => ref u) (fun _ => fneg u))
      (fun _ => by cases δ <;> exact of_decide_eq_true rfl)
  simp only [pivot,bind_time,ref_time,intAdd]
  omega

end
end FastLDMI.Global.Press
