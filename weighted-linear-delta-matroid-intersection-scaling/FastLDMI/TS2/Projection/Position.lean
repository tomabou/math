import FastLDMI.TS2.Projection.Core
import FastLDMI.Pulse.Index

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms Global.Finder
noncomputable section
namespace Projection

open Compress Port
variable {V U K : Type} [DecidableEq V] [DecidableEq U] [Field K] [Fintype V] [Fintype U]
    {s : Slots V} {t : Slots U} {g : U → U} {e : U → V} {π : V → U}
    {B β : Matrix V V K} {A : Matrix U U K} {f y x : V → K} {r : U → K}
    {D R J : Finset V} {d b : Finset U} {w : V → ℕ} {p i j h : V} {k l : U}

variable {u : Record U K}

open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  fill fill_val fill_time cell cell_val cell_time)
variable {a : Axis U} {v : Axis V}

def place (e : U → V) (i : U) (q : V → U) := do
  let j ← read e i
  put q j i

def label (e : U → V) (q : V → U) (L : List U) := roll L ref q (place e)

theorem label_off {L : List U} (e : U → V) (q : V → U) (n : ∀ k ∈ L, e k ≠ i) :
    (label e q L).val i = q i := by
  induction L with
  | nil => rfl
  | cons k L ih =>
    change Function.update (label e q L).val (e k) k i = _
    rw [Function.update_of_ne (n k List.mem_cons_self).symm]
    exact ih fun j m => n j (List.mem_cons_of_mem _ m)

theorem label_on {L : List U} (z : Function.Injective e) (q : V → U) (m : k ∈ L) :
    (label e q L).val (e k) = k := by
  induction L with
  | nil => simp at m
  | cons j L ih =>
    change Function.update (label e q L).val (e j) j (e k) = _
    by_cases u : k = j
    · rw [u,Function.update_self]
    rw [Function.update_of_ne (z.ne u)]
    exact ih ((List.mem_cons.mp m).resolve_left u)

def position (v : Axis V) (a : Axis U) (e : U → V) (k : U) := do
  let q ← tab v fun _ => ref k
  label e q a.indices

theorem position_val (v : Axis V) (a : Axis U) (z : Function.Injective e) (k : U) :
    Function.LeftInverse (position v a e k).val e := fun i => label_on z _ (a.contains i)

theorem position_time (v : Axis V) (a : Axis U) (e : U → V) (k : U) :
    (position v a e k).time ≤ 8+v.len*5+a.len*15 := by
  have x := tab_le v (p:=fun _ => ref k) (n:=1) (fun _ => le_rfl)
  have t := roll_le a.indices (p:=ref) (tab v fun _ => ref k).val (place e)
    (n:=1) (m:=8) (fun _ => le_rfl) (fun _ _ => le_rfl)
  rw [position,bind_time,label]
  unfold Axis.len at *
  omega

end Projection

end
end FastLDMI.TS2
