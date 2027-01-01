import FastLDMI.Tier.Stream.Fan

/-! # Forming the padded row and support bitmap -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material

omit [Fintype V]

def cellAt (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) : Pulse K := do
  let p ← Tier.Emit.physical i
  Pulse.cases p (fun _ => ref 0) fun j => do
    let q ← ref e.symm
    let x ← read q j
    let a ← ref s.item
    let b ← ref a.row
    let y ← read b x
    let v ← ref s.origin
    let t ← ref e.toFun
    let u ← read t v
    let g ← equal (Tier.Emit.ordinal m) u j
    let z ← test g (fun _ => ref (1 : K)) (fun _ => ref 0)
    fsub y z

def bitAt (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) : Pulse Bool := do
  let p ← Tier.Emit.physical i
  Pulse.cases p (fun _ => ref false) fun j => do
    let q ← ref e.symm
    let x ← read q j
    let a ← ref s.item
    let c ← ref a.scope
    bit c x

def ordinary (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :
    Pulse (Instruction K (m+n)) := do
  let a ← ref s.origin
  let q ← ref e.toFun
  let b ← read q a
  let g ← ref (Fin.castAdd n b)
  let u ← tab (Tier.Emit.ordinal (m+n)) (cellAt e s)
  let v ← tab (Tier.Emit.ordinal (m+n)) (bitAt e s)
  ref (.ordinary g u v)

omit [DecidableEq V] in
theorem cellAt_val (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) :
    (cellAt e s i).val = spread n e s i := by
  simp only [cellAt,spread,bind_val,Tier.Emit.physical_val]
  split <;> simp [cases_val,Pulse.read,equal,test_val,fsub,ray,residualRow,base,Star.delta]

omit [Field K] in
theorem bitAt_val (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) :
    (bitAt e s i).val = area n e s i := by
  simp only [bitAt,area,bind_val,Tier.Emit.physical_val]
  split <;> simp [cases_val,Pulse.read,bit]

theorem ordinary_val (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :
    (ordinary n e s).val = gate n e s := by
  simp only [ordinary,bind_val,ref_val,Pulse.read,tab_val,cellAt_val,bitAt_val,gate]
  rfl

omit [DecidableEq V] in
theorem cellAt_time (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) :
    (cellAt e s i).time ≤ 56 := by
  have a := Tier.Emit.physical_time i
  simp only [cellAt,bind_time,cases_time,ref_time,Pulse.read,equal,
    test_time,fsub,ite_self]
  split <;> omega

omit [Field K] in
theorem bitAt_time (e : V ≃ Fin m) (s : Entry V K) (i : Fin (m+n)) :
    (bitAt e s i).time ≤ 32 := by
  have a := Tier.Emit.physical_time i
  simp only [bitAt,bind_time,cases_time,ref_time,Pulse.read,bit]
  split <;> omega

theorem ordinary_time (n : ℕ) (e : V ≃ Fin m) (s : Entry V K) :
    (ordinary n e s).time ≤ 96*(m+n+1) := by
  have i := tab_le (Tier.Emit.ordinal (m+n)) (cellAt_time e s)
  have j := tab_le (Tier.Emit.ordinal (m+n)) (bitAt_time e s)
  rw [Tier.Emit.ordinal_len] at i j
  simp only [ordinary,bind_time,ref_time,Pulse.read]
  omega

end
end FastLDMI.Tier.Stream
