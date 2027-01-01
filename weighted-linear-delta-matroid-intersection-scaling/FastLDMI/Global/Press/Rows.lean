import FastLDMI.Global.Press.Patch

/-! # Using sparse rows to apply a single forward transform -/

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

abbrev Sparse (V K : Type) := V → Option (List (Heavy.Band V K))
abbrev Op (V K : Type) := (V → K) → Pulse (V → K)

def gather (P : Sparse V K) (x : V → K) (z : Signal V K) (i : V) := do
  let a ← Pulse.read P i
  Pulse.cases a (fun _ => do
    let y ← Pulse.fst z
    Pulse.read y i) fun l => do
    let u ← Pulse.snd z
    let b ← sparse l u i
    let t ← Pulse.read x i
    fadd t b

def column (P : Sparse V K) (x : V → K) (z : Signal V K) (η : V → K) (r : K) (i : V) := do
  let b ← gather P x z i
  let t ← Pulse.read η i
  let w ← fmul t r
  fsub b w

def run (v : Axis V) (k : V) (m : Heavy.Machine V K) (P : Sparse V K)
    (η : V → K) (x : V → K) := do
  let f ← ref m.up
  let u ← f x
  let y ← Pulse.fst u
  let r ← Pulse.read y k
  tab v (column P x u η r)

include c o in
theorem gather_val (x : V → K) (i : V) :
    (gather (patches s q m) x (m.up x).val i).val = baseRow k p u f x i := by
  unfold gather
  by_cases h : i ∈ m.special
  · simp only [bind_val,Pulse.read,patches,if_pos h]
    exact (o.explicit x).1.1 i h
  simp only [bind_val,Pulse.read,patches,if_neg h,Pulse.cases,Pulse.snd,fadd,sparse_val c _ h]
  have n : i ≠ k := fun e => h (e ▸ o.blank)
  rw [baseRow,if_neg n,o.others i h]
  apply congrArg (x i + ·)
  unfold offset
  congr 1
  exact List.map_congr_left fun w p => congrArg (w.coeff i * ·) ((o.explicit x).1.2 w p)

include c o in
theorem run_val (v : Axis V) (g x : V → K) :
    (run v k m (patches s q m) (trim k m.price l (baseRow k p u f g)) x).val =
      jump k p m.price l u f g *ᵥ x := by
  ext i
  rw [jump_apply]
  simp only [run,tab_val,bind_val,ref_val,Pulse.fst,Pulse.read,column,fmul,fsub,
    gather_val o c,(o.explicit x).1.1 k o.blank]

end
end FastLDMI.Global.Press
