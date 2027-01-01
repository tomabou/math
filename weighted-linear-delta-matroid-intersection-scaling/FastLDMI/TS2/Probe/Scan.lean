import FastLDMI.TS2.Probe.Product

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Bundle Arms Arbor Global Global.Finder Global.Badge
noncomputable section
namespace Probe

open Physical Compress
open Pulse (ref read put tab roll bind_val bind_time ref_val ref_time tab_val tab_le roll_le roll_val
  test test_val test_time fill fill_val fill_time cell cell_val cell_time vector vector_time vector_val
  invoke invoke_val invoke_time)
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {P : Input V K} {L M : Matrix V V K} {q : V → ℤ} {x : Bed V K}
    {C D : V → Prop} {h i j : V} {φ : V → K} {l : ℤ} {mode : Bool}
    {a n m E : ℕ} {d : Fin a → V} {e : Fin n → V}
    {X : Info V K} {p : Place a n m} {z : State a K}
    {s : Slots (Fin n)} {B : Clock.Surface n K} {Y : Matrix (Fin n) (Fin m) K}
    {u : Fin m → Clock.Row a K} {r : Clock.Row a K}
    {o : Local.Desk K}

variable {v : Linked mode P C D d e x h φ L X p z}

def readAt (p : Place a n m) {b : ℕ} (y : Fin b → Clock.Row a K)
    (i : Fin n) (j : Fin m) := do
  let v ← Pulse.restrict b j.val
  Pulse.cases v (fun _ => ref 0) fun l => do
    let t ← read p.mark i
    let q ← read y l
    read q t

theorem readAt_val (p : Place a n m) (u : Fin m → Clock.Row a K)
    (i : Fin n) (j : Fin m) :
    (readAt p (List.ofFn u).get i j).val = u j (p.mark i) := by
  have b : j.val < (List.ofFn u).length := by simp
  simp only [readAt,bind_val,Pulse.restrict_val,dif_pos b,Pulse.cases,Pulse.read,List.get_ofFn]
  rfl

theorem readAt_time (p : Place a n m) {b : ℕ} (y : Fin b → Clock.Row a K)
    (i : Fin n) (j : Fin m) : (readAt p y i j).time ≤ 22 := by
  simp only [readAt,bind_time,bind_val,Pulse.restrict_time]
  cases (Pulse.restrict b j.val).val <;> exact Nat.le_of_ble_eq_true rfl

def scan (p : Place a n m) (Y : Clock.Msg a K) := do
  let y ← vector Y
  fill (Strip.fin n) (Strip.fin m) (readAt p y)

theorem scan_ok (p : Place a n m) (u : Fin m → Clock.Row a K) :
    (scan p (List.ofFn u)).Ensures (· = front p u) (11+7*m+n*(8+m*26)) := by
  have g := fill_time (Strip.fin n) (Strip.fin m) (readAt_time p (List.ofFn u).get)
  simp only [Strip.fin_len] at g
  constructor
  · ext i j
    simp only [scan,bind_val,vector_val,fill_val,of_apply,readAt_val,front]
  simp only [scan,bind_time,vector_time,vector_val,List.length_ofFn]
  linarith only [g]

def minor (p : Place a n m) (z : State a K) :=
  fill (Strip.fin m) (Strip.fin m) fun i j => do
    let u ← read p.rim i
    let v ← read p.rim j
    let l ← read p.mark u
    let k ← read p.mark v
    cell z.grade k l

theorem minor_ok (p : Place a n m) (z : State a K) :
    (minor p z).Ensures (· = (square p z)ᵀ) (6+m*(8+m*27)) := by
  refine ⟨rfl,(fill_time _ _ (n:=23) (fun _ _ => le_rfl)).trans ?_⟩
  simp only [Strip.fin_len];exact le_rfl

end Probe

end
end FastLDMI.TS2
