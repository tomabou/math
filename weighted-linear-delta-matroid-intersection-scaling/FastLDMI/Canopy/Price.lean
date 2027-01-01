import FastLDMI.Canopy.Build

/-! # The output site of each ordinary pair and all its prices -/
open Sum Finset LDMI
namespace FastLDMI.Harvest.Code
open Numeric Numeric.Entry Unroll Arbor Pulse Redo
variable {V T I K W : Type} [DecidableEq V] [DecidableEq T] [DecidableEq I] [DecidableEq W]
  {k m n h : ℕ} [Field K]
variable (u : Axis (Axes W I)) (r : Axis I) (d : Slot W k) (s : Fin k → Event (Axes T I) K)
  (q : Axes T I → ℤ)

def value (x : Axes W I) :=
  view x (fun h => do
    let a ← ref d.decode
    let b ← read a h
    Pulse.cases b (fun _ => ref 0) fun j => do
      let e ← read s j
      let v ← ref e.hub
      let f ← ref e.low
      let m ← ref f.q
      let l ← ref e.len
      let w ← read m v
      intAdd w l) (fun i => do
        let t ← ref (inr i : Axes T I)
        read q t)

theorem value_val (x : Axes W I) : (value d s q x).val = price d s q x := by
  rcases x with h|i
  · simp only [value,view,Sum.elim_inl,bind_val,ref_val,Pulse.read,cases_val,intAdd,price]
    cases d.decode h <;> rfl
  rfl

theorem value_le (x : Axes W I) : (value d s q x).time ≤ 31 := by
  rcases x with h|i
  · simp only [value,view,Sum.elim_inl,bind_time,ref_time,Pulse.read,cases_time,intAdd]
    split <;> decide
  exact by simp [value,view,Sum.elim,ref_time,Pulse.read]

def sites (p : Axes T I → Fin (k+1)) :=
  tab r fun i => do
    let j ← ref (inl i : I ⊕ I)
    let t ← ref (inr j : Axes T I)
    let a ← read p t
    resolve d q t a

theorem sites_val : (sites r d q (place s)).val =
    fun i => location d q s 0 (inr (inl i)) := by
  simp only [sites,tab_val,bind_val,ref_val,Pulse.read,resolve_val,place,location]

theorem sites_le (p : Axes T I → Fin (k+1)) :
    (sites r d q p).time ≤ 4+r.len*46 := by
  apply tab_le (n:=42)
  intro i
  simp only [bind_time,ref_time,ref_val,Pulse.read]
  have := resolve_le d q (inr (inl i)) (p (inr (inl i)))
  omega

end FastLDMI.Harvest.Code
