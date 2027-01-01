import FastLDMI.Tier.Traverse.Cut

/-! # The set of large pieces and the deck used by the following write -/

open Matrix Finset LDMI
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Traverse
open Polar Arbor Unroll Inventory Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ}

variable {x y : State V K} {t : Policy} {z : View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}

variable [DecidableEq K]

def mark (r : Axis V) (x : State V K) (b : V → ℕ) (m : ℕ) (i : V) : Pulse Bool := do
  let y ← peek x.toStripe i
  Pulse.cases y (fun _ => ref false) fun v => do
    let h ← fst v
    let p ← equal r h i
    test p (fun _ => do
      let k ← read b i
      Pulse.le m k) (fun _ => ref false)

def maskCut (r : Axis V) (t : Policy) (x : State V K) := do
  let g ← ref x.m
  let b ← totals r g
  let m ← ref t.threshold
  mask r (mark r x b m)

omit [Fintype V] in
theorem mark_time (r : Axis V) (x : State V K) (b : V → ℕ) (m : ℕ) (i : V) :
    (mark r x b m i).time ≤ 96 := by
  have k := (peek_spec x.toStripe i).1
  rw [mark,bind_time,cases_time]
  split
  · simp only [ref_time]; omega
  simp only [bind_time,fst,Pulse.equal,test_time,Pulse.read,Pulse.le,ref_time]
  split <;> omega

theorem mark_val (r : Axis V) (x : State V K) (t : Policy) (i : V) :
    (mark r x (totals r x.m).val t.threshold i).val ↔ Large t x i := by
  have e : size (x.part i) = size (fun j => x.m j = i) := rfl
  simp only [mark,bind_val,(peek_spec x.toStripe i).2,Large,e]
  by_cases u : x.m i = i
  · rw [u]
    cases v : x.nodes i <;> simp [cases_val,fst,Pulse.equal,test_val,Pulse.read,
      Pulse.le,totals_val]
  cases x.nodes (x.m i) <;> simp [cases_val,fst,Pulse.equal,test_val,u]

omit [Fintype V] in
theorem maskCut_time (r : Axis V) (x : State V K) (t : Policy) :
    (maskCut r t x).time ≤ 24+r.len*130 := by
  have a := totals_time r x.m
  have b := mask_le r (mark_time r x (totals r x.m).val t.threshold)
  simp only [maskCut,bind_time,ref_val,ref_time]
  omega

theorem maskCut_val (r : Axis V) (x : State V K) (t : Policy) :
    (maskCut r t x).val = boundary t x := by
  ext i
  simp only [maskCut,bind_val,ref_val,mask_val,Axis.mem_bits,mark_val,mem_boundary]

def makeDeck (r : Axis V) (x : State V K) (t : Policy) (j : V → V) (H : Matrix V V K) :
    Pulse (Batch.Deck V K) := do
  let g ← ref x.m
  let w ← maskCut r t x
  let u ← ref x.nodes
  let Y ← ref x.bank
  let b ← tab r (fun _ => ref Y)
  let q ← ref x.q
  let j' ← ref j
  let H' ← ref H
  ref ⟨g,w,u,b,q,j',H'⟩

theorem makeDeck_val (r : Axis V) (x : State V K) (t : Policy) (j : V → V)
    (H : Matrix V V K) : (makeDeck r x t j H).val = arrange t x j H := by
  simp only [makeDeck,bind_val,ref_val,maskCut_val,tab_val,arrange]

omit [Fintype V] in
theorem makeDeck_time (r : Axis V) (x : State V K) (t : Policy) (j : V → V)
    (H : Matrix V V K) :
    (makeDeck r x t j H).time ≤ 48+r.len*135 := by
  have a := maskCut_time r x t
  have b := tab_le r (p:=fun _ => ref x.bank) (n:=1) (fun _ => le_rfl)
  simp only [makeDeck,bind_time,ref_time,ref_val]
  omega

end
end FastLDMI.Tier.Traverse
