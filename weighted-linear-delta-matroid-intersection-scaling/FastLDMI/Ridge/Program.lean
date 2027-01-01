import FastLDMI.Ridge.Step
import FastLDMI.Shear.Drive

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Ridge
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {L : Unroll.Path P U s}
open Crossing
variable {J : Finset (Fin k)} {c : Fin k → ℕ}

variable [DecidableEq K]

def oneMove (v : Axis V) (b : Bool) (o : Event V K) := do
  let h ← ref o.hub
  let f ← delta v b o
  Pulse.join h f

def moves (v : Axis V) (b : Bool) (r : List (Event V K)) :=
  roll r (oneMove v b) [] Pulse.cons

theorem moves_val (v : Axis V) (b : Bool) (r : List (Event V K)) :
    (moves v b r).val = r.map (move b) := by
  induction r with
  | nil => rfl
  | cons o r ih =>
    change (oneMove v b o).val :: (moves v b r).val = _
    simp only [ih,oneMove,bind_val,delta_val,List.map_cons]; rfl

theorem moves_le (v : Axis V) (b : Bool) (r : List (Event V K)) :
    (moves v b r).time ≤ 3 + r.length * (26 + v.len * 20) := by
  have u (o : Event V K) : (oneMove v b o).time ≤ 15 + v.len*20 := by
    simp only [oneMove,bind_time,ref_time,Pulse.join]
    have := delta_time v b o
    omega
  exact (roll_le r [] Pulse.cons u (m:=5) (fun _ _ => le_rfl)).trans
    (by apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; omega)

def lower (o : Event V K) (q : V → ℤ) := do
  let i ← ref o.hub
  let l ← ref o.len
  let y ← intAdd l l
  let u ← read q i
  let t ← intSub u y
  put q i t

theorem lower_val (o : Event V K) (q : V → ℤ) :
    (lower o q).val = dropHub o q := by
  change Function.update q o.hub (q o.hub - (o.len + o.len)) = _
  funext j
  by_cases t : j = o.hub
  · subst j; simp [dropHub,two_mul]
  simp [dropHub,t,Function.update_of_ne t]

def scan (v : Axis V) (r : List (Event V K)) (q : V → ℤ) := do
  let y ← tab v (read q)
  roll r ref y lower

theorem scan_val (v : Axis V) (r : List (Event V K)) (q : V → ℤ) :
    (scan v r.reverse q).val = bottom r q := by
  simp only [scan,bind_val,tab_val,roll_val,ref_val,lower_val,List.foldr_reverse]; rfl

theorem scan_le (v : Axis V) (r : List (Event V K)) (q : V → ℤ) :
    (scan v r q).time ≤ 8 + v.len * 7 + r.length*27 := by
  have x := tab_le v (p:=read q) (n:=3) (fun _ => le_rfl)
  have y := roll_le r (tab v (read q)).val lower (p:=ref) (n:=1) (fun _ => le_rfl)
    (m:=20) (fun _ _ => le_rfl)
  rw [scan,bind_time]
  omega

end
end FastLDMI.Ridge
