import FastLDMI.Global.Press.Bands

/-! # One compiled stage with its column routine -/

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

def bandList (e : Axis U) (D : Layout V U) (m : Heavy.Machine V K) (δ : Bool) := do
  let b ← ref m.bands
  roll b (band e D δ) [] Pulse.cons

theorem bandList_val (e : Axis U) (D : Layout V U) (m : Heavy.Machine V K) (δ : Bool) :
    (bandList e D m δ).val = m.bands.map (extend D δ) := by
  simp only [bandList,bind_val,ref_val,roll_val,band_val]
  induction m.bands with
  | nil => rfl
  | cons w l ih => rw [List.foldr_cons,List.map_cons,← ih];rfl

theorem bandList_le (e : Axis U) (D : Layout V U) (m : Heavy.Machine V K) (δ : Bool) :
    (bandList e D m δ).time ≤ 2+(3+m.bands.length*((20+e.len*18)+5+6)) :=
  Nat.add_le_add_left (roll_le _ _ _ (band_le e D δ) (m:=5) (fun _ _ => le_rfl)) _

def compile (e : Axis U) (D : Layout V U) (k : V) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) (δ : Bool) := do
  let C ← maskAt e D
  let b ← ranking e D s q
  let L ← index D m
  let A ← bandList e D m δ
  let z ← pivot e D a l η δ
  let B ← Pulse.cons z A
  let f ← ref (core D k m η δ)
  ref (⟨C,b,L,B,f⟩ : Stage U K)

theorem compile_val (e : Axis U) (D : Layout V U) (k : V) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) (δ : Bool) :
    (compile e D k s q a l m η δ).val = stage D k s q a l m η δ := by
  simp only [compile,bind_val,ref_val,mask_val,ranking_val,index_val,bandList_val,pivot_val]
  rfl

include o in
theorem compile_le (e : Axis U) (D : Layout V U) (q : V → ℤ)
    (a l : ℤ) (η : V → K) (δ : Bool) :
    (compile e D k s q a l m η δ).time ≤ (e.len+1)*(100+100*γ*side s h) := by
  have z := bandList_le e D m δ
  have c := mask_le e D
  have g := ranking_le e D s q
  have j := index_le D m
  have b := pivot_le e D a l η δ
  simp only [compile,bind_time,ref_time,Pulse.cons]
  have t := Nat.mul_le_mul_left e.len o.sources
  nlinarith only [o.width,o.sources,t,c,g,j,b,z,Nat.zero_le (e.len*(γ*side s h)),
    Nat.zero_le e.len,Nat.zero_le (γ*side s h)]

end
end FastLDMI.Global.Press
