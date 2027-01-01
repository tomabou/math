import FastLDMI.Global.Press.Recover

/-! # Evaluating the normalization response on every live label -/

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

def addTerm (z : ℕ → K) (i : V) (w : Heavy.Band V K) := do
  let f ← ref w.coeff
  let u ← Pulse.read f i
  let j ← ref w.key
  let v ← Pulse.read z j
  fmul u v

def addAll (m : Heavy.Machine V K) (z : ℕ → K) (i : V) := do
  let b ← ref m.bands
  roll b (addTerm z i) 0 fadd

theorem addAll_val (m : Heavy.Machine V K) (z : ℕ → K) (i : V) :
    (addAll m z i).val = offset m z i := by
  simp only [addAll,bind_val,ref_val,roll_val,offset]
  induction m.bands with
  | nil => rfl
  | cons w b ih => rw [List.foldr_cons,List.map_cons,List.sum_cons,← ih];rfl

theorem addAll_le (m : Heavy.Machine V K) (z : ℕ → K) (i : V) :
    (addAll m z i).time ≤ 2+(3+m.bands.length*24) :=
  Nat.add_le_add_left (roll_le (n:=15) (m:=3) _ _ _ (fun _ => le_rfl) (fun _ _ => le_rfl)) _

def sense (v : Axis V) (m : Heavy.Machine V K) (z : Signal V K) (g : V → K) (i : V) := do
  let l ← ref m.special
  let a ← Delivery.contains v i l
  test a (fun _ => do
      let r ← Pulse.fst z
      Pulse.read r i) (fun _ => do
      let r ← Pulse.snd z
      let b ← addAll m r i
      let u ← Pulse.read g i
      fadd u b)

include o in
theorem sense_val (v : Axis V) (g : V → K) (i : V) :
    (sense v m (m.up g).val g i).val = baseRow k p u f g i := by
  simp only [sense,bind_val,ref_val,test_val,contains_ok]
  by_cases h : i ∈ m.special
  · rw [if_pos h]; exact (o.explicit g).1.1 i h
  rw [if_neg h]
  simp only [Pulse.snd,addAll_val,Pulse.read,fadd]
  have n : i ≠ k := fun e => h (e ▸ o.blank)
  rw [baseRow,if_neg n,o.others i h]
  apply congrArg (g i + ·)
  unfold offset
  congr 1
  exact List.map_congr_left fun w b => congrArg (w.coeff i * ·) ((o.explicit g).1.2 w b)

theorem sense_le (v : Axis V) (m : Heavy.Machine V K) (z : Signal V K) (g : V → K) (i : V) :
    (sense v m z g i).time ≤ 32 + m.special.length*12 + m.bands.length*24 := by
  have := contains_le v i m.special
  have := addAll_le m z.2 i
  simp only [sense,bind_time,ref_time,ref_val,test_time,Pulse.fst,Pulse.snd,Pulse.read,fadd]
  split <;> omega

end
end FastLDMI.Global.Press
