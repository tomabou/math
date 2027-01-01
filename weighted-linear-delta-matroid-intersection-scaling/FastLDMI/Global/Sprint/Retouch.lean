import FastLDMI.Global.Sprint.Restore
import FastLDMI.Pulse.Matrix
import FastLDMI.Window.Weak.Profile

/-! # Applying a computed reorientation on both axes -/

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Global.Sprint
open Numeric Distance Arbor Tier Polar Gliding Gliding.Canopy
noncomputable section
variable {T W I V K : Type} [Field K] [Fintype T] [Fintype I] [Fintype V]
  [DecidableEq T] [DecidableEq W] [DecidableEq I] [DecidableEq V]
  {B : Numeric.Tree T W} {P : Finset W} {S : Chart T I K}
  {U U' : Store (Axes T I) K} {D : MatrixD (Axes T I) W}
  {A G L : Square T I K} {x y : Store V K} {p : Motion.Decision V K}
  {m N n d j : ℕ} {k : ℤ} {R : V → Prop}
  {X Y H C : Matrix V V K} {M : Polar.Change V K} {Q : Arbor.Input V K}
  {a : Axis W} {v : Axis V} {ε γ : ℝ} {β : MM.Bank}

open Pulse

def owners (v : Axis V) := tab v (fun _ => ref (none : Option V))

def allMask (v : Axis V) := mask v (fun _ => ref true)

theorem owners_val (v : Axis V) :
    (owners v).val = (Bin.empty (K:=K)).owner := rfl

theorem mask_eq (v : Axis V) : (allMask v).val = univ := by
  ext i; simp [allMask,mask_val,Axis.mem_bits]

def act (v : Axis V) (t : Session.Capsule V K) (Y : Matrix V V K) := do
  let r ← t Y
  let s ← flip v v r
  let u ← t s
  flip v v u

def pay (h l : ℕ) := h+1+(6+l*(8+l*11)+1+(h+1+(6+l*(8+l*11))))

theorem act_ok (v : Axis V) {t : Session.Capsule V K}
    (h : Flight.Action H n t) (Y : Matrix V V K) :
    (act v t Y).Ensures (· = Table.inBasis H Y) (pay n v.len) := by
  obtain ⟨a,c⟩ := h Y
  obtain ⟨b,d⟩ := h (t Y).valᵀ
  constructor
  · simp only [act,bind_val,flip_val]
    rw [b,a]
    simp only [transpose_mul,transpose_transpose,
      Table.inBasis,Matrix.mul_assoc]
  simp only [act,bind_time,bind_val,flip_val,pay]
  exact Nat.add_le_add (Nat.add_le_add_right c _)
    (Nat.add_le_add (Nat.add_le_add_right (flip_time ..) _)
      (Nat.add_le_add (Nat.add_le_add_right d _) (flip_time ..)))

variable [DecidableEq K]

def orient (v : Axis V) (β : MM.Bank) (x : Store V K) :=
  Layering.orient v β (by decide : 0 < 2) (Bin.empty (K:=K)).owner univ 2 x

def reorient (v : Axis V) (β : MM.Bank) (x : Store V K) := do
  let o ← owners v
  let s ← allMask v
  let d ← ref 2
  Pulse.invoke (Layering.orient v β (by decide : 0 < 2) o s d x)

theorem reorient_val (v : Axis V) (β : MM.Bank) (x : Store V K) :
    (reorient v β x).val = (orient v β x).value := by
  rw [reorient,bind_val,bind_val,bind_val,mask_eq,owners_val (K:=K)]
  rfl

theorem reorient_time (v : Axis V) (β : MM.Bank) (x : Store V K) :
    (reorient v β x).time ≤ 13+10*v.len+(orient v β x).cost := by
  have p : (owners v).time ≤ 4+v.len*5 := tab_le v (n:=1) (fun _ => le_rfl)
  have q : (allMask v).time ≤ 4+v.len*5 := mask_le v (n:=1) (fun _ => le_rfl)
  rw [reorient,bind_time,bind_time,bind_time,mask_eq,owners_val (K:=K)]
  change (owners v).time+1+((allMask v).time+1+(1+1+(1+(orient v β x).cost))) ≤ _
  omega

def retouch (v : Axis V) (β : MM.Bank) (z : Pair V K) := do
  let x ← Pulse.fst z
  let G ← Pulse.snd z
  let r ← reorient v β x
  let y ← ref r.tree
  let t ← ref r.act
  let G' ← act v t G
  Pulse.join y G'

def payment (n l : ℕ) := 32+10*l+n+pay n l

end
end FastLDMI.Global.Sprint
