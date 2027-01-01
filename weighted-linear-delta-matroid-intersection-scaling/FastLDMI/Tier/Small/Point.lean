import FastLDMI.Tier.Rectangular.Sweep
import FastLDMI.Tier.Rectangular.Edit
import FastLDMI.Tier.Focus.Load

/-! # The contact to insert at one physical location -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Tier.Small
open Arbor Traverse Stream Polar Polar.Frontier Pulse MM MM.Schur Material
open Emit (ordinal ordinal_len)
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {a b p q m n k H : ℕ} {x y : Traverse.State V K} {t : Policy}
  {r : Axis V} {s s' : Traverse.Entry V K} {e : V ≃ Fin m}
  {es : List (Traverse.Entry V K)} {F : Jobs V K k}
  {α β : Fin k} {i j h : Fin m} {u w : Fin n}
  {A B : Sq K (m+n)} {G L : Square K m k}
  {D : Finset (Fin m)} {Z : Finset V}


def subtract (e : V ≃ Fin m) (s : Traverse.Entry V K) (i j : Fin m) (x : K) := do
  let u ← ref e.symm
  let p ← read u i
  let q ← read u j
  let t ← ref s.item
  let b ← ref t.low
  let A ← ref b.B
  let z ← cell A p q
  fsub x z

def subtractAt (e : V ≃ Fin m) (s : Traverse.Entry V K) (i j : Fin (m+n)) (x : K) := do
  let y ← Emit.physical i
  Pulse.cases y (fun _ => ref x) fun p => do
    let z ← Emit.physical j
    Pulse.cases z (fun _ => ref x) fun q => subtract e s p q x

section
omit [Fintype V] [DecidableEq V]

theorem subtract_time (e : V ≃ Fin m) (s : Traverse.Entry V K) (i j : Fin m) (x : K) :
    (subtract e s i j x).time ≤ 27 := le_rfl

theorem subtractAt_time (e : V ≃ Fin m) (s : Traverse.Entry V K) (i j : Fin (m+n)) (x : K) :
    (subtractAt e s i j x).time ≤ 52 := by
  have u := Emit.physical_time i
  have v := Emit.physical_time j
  simp only [subtractAt,bind_time,cases_time,ref_time]
  split
  · omega
  next p _ =>
    split
    · omega
    next q _ =>
      have := subtract_time e s p q x; omega

theorem subtractAt_eq (e : V ≃ Fin m) (s : Traverse.Entry V K) (i j : Fin m) (x : K) :
    (subtractAt e s (Fin.castAdd n i) (Fin.castAdd n j) x).val =
      x - s.item.low.B (e.symm i) (e.symm j) := by
  simp [subtractAt,Emit.physical_val,cases_val,subtract,fsub,Pulse.read]

end

end
end FastLDMI.Tier.Small
