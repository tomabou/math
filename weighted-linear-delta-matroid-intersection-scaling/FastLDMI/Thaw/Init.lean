import FastLDMI.Thaw.Run

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Thaw
open Arbor Polar Unroll Shear Pulse Parcel Spool
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype W] [DecidableEq W] {C U D : Finset V} {i j : V} {A : Matrix V W K}
  {a n d k t z m h l β : ℕ} {v : Axis V} {w : Axis W}
  {T : MM.Seed} {P : Input V K} {s : Fin k → Event V K} {o : Event V K} 
  {r : List (Event V K)} {q q' : V → ℤ} {f g : ℤ → ℕ} {x y : ℤ}
  {M R p : ℕ} {Z : List (Move V K)} {b : Bool} {u : Fin k} {w₀ : Unroll.Path P U s}
open Ridge Crossing Scant Peel
variable {J : Finset (Fin k)} {c : Fin k → ℕ}
variable {H B G : Finset (Fin k)} {α γ ρ : Fin k}
variable {B₀ A₀ : Matrix V V K} {L : List (Term V V K)} {δ ω : V → K} {r₀ : List V}
variable [DecidableEq K]

def label (v : Axis V) (o : Event V K) := do
  let c ← ref o.scope
  let a ← countOn v c (fun _ => ref true)
  Pulse.join a o

theorem label_val (v : Axis V) (o : Event V K) : (label v o).val = tag o := by
  simp [label,Peel.tag,countOn_val,Pulse.join]

theorem label_le (v : Axis V) (o : Event V K) : (label v o).time ≤ 10+v.len*21 := by
  have h := countOn_le v o.scope (n:=1) (f:=fun _ => ref true) (fun _ => le_rfl)
  simp only [label,bind_time,ref_time,ref_val,Pulse.join]
  omega

def labels (v : Axis V) (r : List (Event V K)) := roll r (label v) [] Pulse.cons

theorem labels_val (v : Axis V) (r : List (Event V K)) :
    (labels v r).val = r.map tag := by
  induction r with
  | nil => rfl
  | cons o r ih =>
    change (label v o).val :: (labels v r).val = _
    rw [ih,label_val,List.map_cons]

theorem labels_le (v : Axis V) (r : List (Event V K)) :
    (labels v r).time ≤ 3 + r.length*(21+21*v.len) :=
  (roll_le r [] Pulse.cons (label_le v) (m:=5) (fun _ _ => le_rfl)).trans
    (by apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; omega)

def restore (T : MM.Seed) (v : Axis V) (r : List (Event V K)) (A : Matrix V V K) := do
  let t ← ref v.len
  let x ← rev r []
  let l ← labels v x
  sweep T v t l A

def cost (M β R : ℕ) := 7000*β*R^3*M^2*M^2

theorem cap (F : Setup T K v v M β R) (s : Fin k → Event V K) (k₀ : k ≤ v.len) :
    2+(10*k+1+1+(3+k*(21+21*v.len)+1+fee M β R s univ)) ≤ cost M β R := by
  have m := F.base
  have z := k₀.trans m
  have b := F.scale
  have j := Nat.mul_le_mul z m
  have y : credit s univ ≤ M^2*R := (total_credit s univ v).trans (Nat.mul_le_mul m F.bits)
  have p := Nat.mul_le_mul_left (6000*β*R^2*M^2) y
  have x : 1 ≤ M^2 := one_le_pow₀ F.side
  have g := Nat.mul_le_mul_left (M^2) x
  have h := Nat.mul_le_mul_left (M^2) z
  have d := Nat.le_mul_of_pos_left (M^2*M^2) (Nat.mul_pos F.fuel.pos
    (show 0 < R^3 from pow_pos (by omega) _))
  rw [fee,cost,card_univ,Fintype.card_fin]
  linarith only [p,d,j,z,x,g,h]

end
end FastLDMI.Thaw
