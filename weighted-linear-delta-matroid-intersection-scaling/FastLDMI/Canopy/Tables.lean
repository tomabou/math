import FastLDMI.Canopy.Lookup

/-! # Costed pointer tests and coefficient entries -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]

abbrev Cache (W I : Type) (k : ℕ) := Fin (k+1) → I ⊕ I → Axes W I

def pointers (d : Slot W k) (s : Fin k → Event (Axes T I) K) : Cache W I k :=
  fun n => ptr d s n.val

def ownerAt (d : Slot W k) (s : Fin k → Event (Axes T I) K) (x : Axes W I) :=
  view x (fun h => do
    let dec ← ref d.decode
    let b ← read dec h
    Pulse.cases b (fun _ => ref none) (fun a => do
      let e ← read s a
      let j ← ref e.hub
      view j (fun _ => ref none) (fun i => ref (some i)))) (fun i => ref (some i))

theorem ownerAt_val (d : Slot W k) (s : Fin k → Event (Axes T I) K) (x : Axes W I) :
    (ownerAt d s x).val = owner d s x := by
  rcases x with h|i
  · simp only [ownerAt,view,Sum.elim_inl,bind_val,ref_val,Pulse.read,cases_val,owner]
    cases d.decode h with
    | none => rfl
    | some a =>
      cases e : (s a).hub <;> simp [e,Sum.elim]
  rfl

theorem ownerAt_le (d : Slot W k) (s : Fin k → Event (Axes T I) K) (x : Axes W I) :
    (ownerAt d s x).time ≤ 22 := by
  rcases x with h|i
  · simp only [ownerAt,bind_time,view,Sum.elim_inl,ref_val,ref_time,Pulse.read,cases_time]
    cases d.decode h with
    | none => simp
    | some a => dsimp only; cases (s a).hub <;> simp [Sum.elim]
  simp [ownerAt,view,Sum.elim]

def checkPtr (u : Axis (Axes W I)) (A : Cache W I k) (r : Fin (k+1)) (i : I ⊕ I)
    (x : Axes W I) := do
  let m ← read A r
  let j ← read m i
  equal u j x

def factor (u : Axis (Axes W I)) (d : Slot W k) (s : Fin k → Event (Axes T I) K)
    (A : Cache W I k) (h : W) (x : Axes W I) := do
  let dec ← ref d.decode
  let e ← read dec h
  Pulse.cases e (fun _ => ref 0) fun a => do
    let o ← ownerAt d s x
    Pulse.cases o (fun _ => ref 0) fun i => do
      let b ← checkPtr u A a.castSucc i x
      test b (fun _ => do
        let c ← read s a
        let f ← ref c.row
        let z ← ref (inr i : Axes T I)
        read f z) (fun _ => ref 0)

theorem factor_val (u : Axis (Axes W I)) (d : Slot W k) (s : Fin k → Event (Axes T I) K)
    (h : W) (x : Axes W I) : (factor u d s (pointers d s) h x).val = coeff d s h x := by
  simp only [factor,bind_val,ref_val,Pulse.read,cases_val,ownerAt_val,checkPtr,test_val,equal,
    pointers,Fin.val_castSucc,decide_eq_true_eq,coeff]
  cases d.decode h <;> cases owner d s x <;> rfl

theorem factor_le (u : Axis (Axes W I)) (d : Slot W k) (s : Fin k → Event (Axes T I) K)
    (A : Cache W I k) (h : W) (x : Axes W I) : (factor u d s A h x).time ≤ 65 := by
  have := ownerAt_le d s x
  simp only [factor,bind_time,ref_val,ref_time,Pulse.read,cases_time,checkPtr,test_time,equal]
  split
  · omega
  split
  · omega
  split <;> omega

def factors (z : Axis W) (u : Axis (Axes W I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) (A : Cache W I k) :=
  tab z fun h => tab u (factor u d s A h)

theorem factors_val (z : Axis W) (u : Axis (Axes W I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) :
    (factors z u d s (pointers d s)).val = coeff d s := by
  simp only [factors,tab_val,factor_val]

theorem factors_le (z : Axis W) (u : Axis (Axes W I)) (d : Slot W k)
    (s : Fin k → Event (Axes T I) K) (A : Cache W I k) :
    (factors z u d s A).time ≤ 4+z.len*(4+u.len*69+4) :=
  tab_le z fun h => tab_le u (factor_le u d s A h)

end FastLDMI.Harvest.Code
