import FastLDMI.Prefer.Agreement
import FastLDMI.Redo.Call

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit Response
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}
open Pulse Redo
variable {v : Axis V} {ε S U B C : ℝ} {T : Kernels} {M N u H a : ℕ}

def line (v : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (o : Adapt.Output K k n)
    (g : Fin k → Action V K) (m : V → V) (X : Matrix V V K) (i : Fin k) := do
  let z ← read s i
  let y ← read g i
  let t ← ref o.step
  let a ← read t i
  let p ← ref a.price
  let q ← tab v fun j => do
    let l ← read e j
    read p l
  let x ← ref (Bed.mk m q X)
  let h ← ref y.hub
  let r ← ref y.row
  let c ← ref z.scope
  let l ← ref z.len
  ref (Event.mk c h r l x)

theorem line_time (v : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (o : Adapt.Output K k n)
    (g : Fin k → Action V K) (m : V → V) (X : Matrix V V K) (i : Fin k) :
    (line v e s o g m X i).time ≤ 40 + v.len*11 := by
  have u := tab_le v (p:=fun j => do let l ← read e j; read (o.step i).price l)
    (n:=7) (fun _ => le_rfl)
  simp only [line,bind_time,ref_val,ref_time,Pulse.read] at *
  omega

theorem line_val (p : Plan Q w e R o) (v : Axis V) (i : Fin k) :
    (line v e s o (acts e o) id 0 i).val = Fold.labels s (acts e o) (prices w e o) i := by
  have h := (p.done.row i i.isLt).lower
  simp only [line,bind_val,ref_val,Pulse.read,tab_val,h]
  rfl

structure Packet (V K : Type) (k : ℕ) where
  actions : Fin k → Action V K
  labels : List (Event V K)

def packet (w : Path P D s) (e : V ≃ Fin n) (o : Adapt.Output K k n) : Packet V K k :=
  ⟨acts e o,List.ofFn (Fold.labels s (acts e o) (prices w e o))⟩

def record (v : Axis V) (e : V ≃ Fin n) (s : Fin k → Event V K) (o : Adapt.Output K k n) := do
  let g ← tab (slots k) (act v e o)
  let m ← tab v (fun i => ref i)
  let X ← tab v fun _ => tab v fun _ => ref (0 : K)
  let r ← roll (List.finRange k) (line v e s o g m (Matrix.of X)) [] Pulse.cons
  ref (Packet.mk g r)

theorem record_val (p : Plan Q w e R o) (v : Axis V) :
    (record v e s o).val = packet w e o := by
  have b : (tab (slots k) (act v e o)).val = acts e o := rfl
  have d : (tab v fun i => ref i).val = id := rfl
  have r : Matrix.of (tab v fun _ => tab v fun _ => ref (0:K)).val = 0 := rfl
  simp only [record,bind_val,b,d,r,roll_val,line_val p,Pulse.cons,ref_val,packet,List.ofFn_eq_map]
  rw [List.map_eq_foldr]

end
end FastLDMI.Prefer
