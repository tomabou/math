import FastLDMI.Global.Press.Compile

/-! # The complete reversible stage in the ambient table -/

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

def pair (D : Layout V U) (k : V) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) :=
  (stage D k s q a l m η false, stage D k s q a l m η true)

def install (e : Axis U) (v : Axis V) (D : Layout V U) (k : V)
    (s : Slots V) (q : V → ℤ) (a l : ℤ) (m : Heavy.Machine V K) (g : V → K) := do
  let η ← normalize v k m l g
  let z ← compile e D k s q a l m η false
  let y ← compile e D k s q a l m η true
  Pulse.join z y

include o in
theorem install_ok (e : Axis U) (v : Axis V) (D : Layout V U)
    (q : V → ℤ) (a l : ℤ) (g : V → K) (b : v.len ≤ e.len) :
    (install e v D k s q a l m g).Ensures
      (· = pair D k s q a l m (trim k m.price l (baseRow k p u f g)))
      (400*(e.len+1)*(γ+1)*side s h) := by
  let w := trim k m.price l (baseRow k p u f g)
  unfold install
  apply Ensures.mono
  · apply Pulse.fixed (normalize_val o v l g) (normalize_le o v l g)
    apply Pulse.fixed (compile_val ..) (compile_le o e D q a l w false)
    apply Pulse.fixed (compile_val ..) (compile_le o e D q a l w true)
    exact (show (Pulse.join _ _).Ensures _ 4 from ⟨rfl,le_rfl⟩)
  have j : 1 ≤ side s h := Nat.succ_pos _
  have t := Nat.mul_le_mul_right (100+40*γ*side s h) (Nat.add_le_add_right b 1)
  nlinarith only [t,j,Nat.mul_le_mul_left e.len j,Nat.zero_le e.len,
    Nat.zero_le (γ*side s h),Nat.zero_le (e.len*γ*side s h)]

theorem stage_same (D : Layout V U) (k : V) (s : Slots V) (q : V → ℤ)
    (a l : ℤ) (m : Heavy.Machine V K) (η : V → K) :
    (stage D k s q a l m η false).test = (stage D k s q a l m η true).test := by
  unfold Stage.test
  have b : (stage D k s q a l m η false).span = (stage D k s q a l m η true).span := rfl
  rw [b]
  congr 1
  funext L i
  apply propext
  simp only [Stage.covers,stage,List.mem_cons,List.mem_map,or_and_right,exists_or,
    exists_eq_left]
  simp [extra,extend]

end
end FastLDMI.Global.Press
