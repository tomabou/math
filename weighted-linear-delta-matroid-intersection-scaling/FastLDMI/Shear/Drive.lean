import FastLDMI.Shear.Bound

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Shear
open Arbor Polar Unroll Isle Small Shade Veil
noncomputable section
variable {V K W : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype W] [DecidableEq W]
  {C D J : Finset V} {P Q : Input V K} {i j h : V} {L M N : Matrix V V K}
  {x y : Store V K} {z : Answer V K} {o : Event V K} {r s : List (Event V K)}
  {X Y : Stripe V K} {t n B c k : ℕ} {f : V → K} {φ : Finset V → Bool} 
  {A : Matrix V W K} {E : Matrix W V K} {l : List V} {b : Bool}
open Pulse
variable [DecidableEq K]
open Small.Code
variable {p : Packet V W K}

def rev {α : Type} : List α → List α → Pulse (List α)
  | [], y => ref y
  | x::xs, y => do
    let _ ← ref x
    let _ ← ref xs
    let z ← Pulse.cons x y
    rev xs z

theorem rev_val {α : Type} (s y : List α) : (rev s y).val = s.reverse ++ y := by
  induction s generalizing y with
  | nil => simp [rev]
  | cons x s ih => simp [rev,Pulse.cons,ih]

theorem rev_time {α : Type} (s y : List α) : (rev s y).time = 10*s.length + 1 := by
  induction s generalizing y with
  | nil => simp [rev]
  | cons x s ih =>
    simp only [rev,bind_time,ref_time,Pulse.cons,ih,List.length_cons]
    omega

def order (b : Bool) (r : List (Event V K)) := if b then r else r.reverse

def drive (v : Axis V) (w : Axis W) (C D : Finset V) (s : List (Event V K))
    (k t : ℕ) (b : Bool) (r : List (Event V K)) (A : Matrix V W K) := do
  let l ← collect v C
  let y ← test b (fun _ => ref r) (fun _ => rev r [])
  run v w C D l s k t b y A

theorem drive_val (v : Axis V) (w : Axis W) (C D : Finset V) (s : List (Event V K))
    (k t : ℕ) (b : Bool) (r : List (Event V K)) (A : Matrix V W K) :
    (drive v w C D s k t b r A).val = (pass v w C D s k t b (order b r) A).val := by
  simp only [drive,bind_val,test_val,ref_val,rev_val,List.append_nil,order,pass,listing]

theorem drive_le (v : Axis V) (w : Axis W) (C D : Finset V) (s : List (Event V K))
    (k t : ℕ) (b : Bool) (r : List (Event V K)) (A : Matrix V W K) :
    (drive v w C D s k t b r A).time ≤
      10+27*v.len+10*r.length+(pass v w C D s k t b (order b r) A).time := by
  simp only [drive,bind_time,test_time,ref_time,rev_time,test_val,ref_val,rev_val,
    List.append_nil,order,pass,listing]
  have := collect_le v C
  split <;> omega

def transport (b : Bool) (φ : Finset V → Bool) (r : List (Event V K)) :=
  if b then (forward φ r)⁻¹ else forward φ r

theorem ordered (g : ListOK C r) (b : Bool) (φ : Finset V → Bool) :
    ListOK C (order b r) ∧ seq b φ (order b r) = transport b φ r := by
  cases b
  · exact ⟨g.rev,seq_false g _⟩
  exact ⟨g,seq_true g _⟩

theorem kept_cost (b : Bool) (r : List (Event V K)) (D : Finset V)
    (φ : Finset V → Bool) (t : ℕ) :
    (order b r).length = r.length ∧ light D φ t (order b r) = light D φ t r ∧
      (order b r).countP (heavy D t) = r.countP (heavy D t) := by
  cases b <;> simp [order,light]


end
end FastLDMI.Shear
