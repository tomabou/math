import FastLDMI.Tier.Reform.Geometry

/-!
# Setting the new starting prices and the first contact table

All persisted component maps are still in old coordinates. The physical
pivot already put the open coordinates in the required new leaf bases.
-/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Reform
open Polar Arbor Traverse Pulse Stream MM MM.Schur Polar.Frontier TimeSplit
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {m n k j H N M u a : ℕ} {e : V ≃ Fin m} {s : Traverse.Entry V K}
  {F : Jobs V K k} {r : Axis V} {D : Finset (Fin m)} {i : Fin k}
  {X : Square K m k} {R : Rect K k m} {Y : Sq K m} {q : V → ℤ}
  {A : Polar.Change (Fin m) K} {o : Adapt.Output K k m} {U : Sweep.Tables K k m}
  {S₀ T₀ B C ε : ℝ} {g : Kernels}

open Tier.Emit (ordinal ordinal_len)

def extract (F : Jobs V K k) := tab (ordinal k) fun i => do
  let x ← Pulse.read F i
  ref x.item

def starting (e : V ≃ Fin m) (q : V → ℤ) (D : Finset (Fin m)) :=
  tab (ordinal m) fun j => do
    let v ← ref e.symm
    let i ← Pulse.read v j
    let d ← Pulse.read q i
    let w ← bit D j
    test w (fun _ => intNeg d) (fun _ => ref d)

def negative (Y : Sq K m) :=
  fill (ordinal m) (ordinal m) fun i j => do
    let a ← Pulse.cell Y i j
    fneg a

def inputs (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (R : Rect K k m) (Y : Sq K m) : Redo.Inputs K k m :=
  ⟨R,zones e F,lengths F,start e q D,-Y⟩

def feed (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (R : Rect K k m) (Y : Sq K m) := do
  let x ← extract F
  let f ← ref e.symm
  let z ← Redo.zones f x
  let l ← Redo.lens x
  let p ← starting e q D
  let B ← negative Y
  ref (Redo.Inputs.mk R z l p B)

section
omit [Fintype V] [DecidableEq V]

omit [Field K] in
theorem extract_time (F : Jobs V K k) : (extract F).time ≤ 4+k*9 := by
  exact (tab_le (ordinal k) (p:=fun i => do let s ← Pulse.read F i; ref s.item)
    (n:=5) (fun _ => le_rfl)).trans (by rw [ordinal_len])

omit [Field K] in
theorem extract_val (F : Jobs V K k) : (extract F).val = items F := rfl

theorem starting_val (e : V ≃ Fin m) (q : V → ℤ) (D : Finset (Fin m)) :
    (starting e q D).val = start e q D := by
  simp [starting,tab_val,Pulse.read,bit,test_val,intNeg,start]
  rfl

theorem starting_time (e : V ≃ Fin m) (q : V → ℤ) (D : Finset (Fin m)) :
    (starting e q D).time ≤ 4+m*24 := by
  refine (tab_le (ordinal m) (n:=20) ?_).trans (by rw [ordinal_len])
  intro j
  simp only [bind_time,Pulse.read,ref_time,bit,test_time,intNeg]
  split <;> decide

theorem negative_time (Y : Sq K m) : (negative Y).time ≤ 6+m*(8+m*14) := by
  refine (fill_time (ordinal m) (ordinal m) (n:=10) ?_).trans (by rw [ordinal_len])
  exact fun _ _ => le_rfl

theorem negative_val (Y : Sq K m) : (negative Y).val = -Y := rfl

end

omit [Fintype V] in
theorem feed_val (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (R : Rect K k m) (Y : Sq K m) :
    (feed e F q D R Y).val = inputs e F q D R Y := by
  simp only [feed,bind_val,ref_val,extract_val,Redo.zones_val,starting_val,negative_val]
  rfl

omit [Fintype V] in
theorem feed_time (e : V ≃ Fin m) (F : Jobs V K k) (q : V → ℤ) (D : Finset (Fin m))
    (R : Rect K k m) (Y : Sq K m) (h : k ≤ m) :
    (feed e F q D R Y).time ≤ 96*(m+1)^2 := by
  have u := extract_time F
  have v := Redo.zones_time e.symm (items F)
  have c := Redo.lens_time (items F)
  have p := starting_time e q D
  have b := negative_time Y
  simp only [feed,bind_time,ref_time,ref_val,extract_val]
  nlinarith [Nat.mul_le_mul_right m h]

end
end FastLDMI.Tier.Reform
