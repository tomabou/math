import FastLDMI.Global.Marked.Load

/-! # Writing the updated marked state and preserving the complete visibility mask -/

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Global.Marked
open Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section

variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A A' : Mat (Axes T I) K} {α : I → ℤ} {B : Numeric.Tree T W}
    {y y' : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N M u R τ fee g n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I}

open Pulse Tier.Panel

/-- The full visibility mask, empty bank and zero correction persist between marked calls. -/
def writeBack (x : Band T I K) (y : Numeric.Face T I K) (s : State T I K) := do
  let old ← Pulse.fst x
  let f ← ref old.snap
  let a ← ref f.saved
  let b ← ref f.bank
  let w ← ref a.visible
  let z ← ref a.offset
  let c ← ref y.chart
  let o ← ref y.origin
  let m ← ref y.marks
  let u ← ref c.live
  let p ← ref c.price
  let A ← ref c.mat
  let X ← Pulse.fst s
  let G ← Pulse.snd s
  let r ← ref (Tier.Record.mk o w z)
  let v ← ref (Tier.Install.Snapshot.mk r b X)
  let k ← ref (Memory.mk u p m v)
  let t ← Pulse.join G A
  Pulse.join k t

theorem write_val (y y' : Numeric.Face T I K) (X : Store (Axes T I) K)
    (G : Square T I K) (s : State T I K) :
    (writeBack (raw y X G) y' s).val = raw y' s.1 s.2 := rfl

theorem write_time (x : Band T I K) (y : Numeric.Face T I K) (s : State T I K) :
    (writeBack x y s).time = 46 := by
  simp only [writeBack,bind_time,ref_time,Pulse.fst,Pulse.snd,Pulse.join]

def pay (v : Axis (Axes T I)) (S : Chart T I K) := do
  let f ← ref S.fee
  tab v fun i => Pulse.view i (fun _ => ref (0:ℤ)) fun j =>
    Pulse.view j (read f) (read f)

theorem pay_val (v : Axis (Axes T I)) (S : Chart T I K) :
    (pay v S).val = (plant S).pay := by
  funext i
  rcases i with _|(_|_) <;> rfl

theorem pay_time (v : Axis (Axes T I)) (S : Chart T I K) :
    (pay v S).time ≤ 6+v.len*13 := by
  rw [pay,bind_time,ref_time,show 6 = 1+1+4 from rfl,Nat.add_assoc (1+1)]
  apply Nat.add_le_add_left
  apply tab_le v (n:=9)
  rintro (_|(_|_)) <;> simp only [Pulse.view,Sum.elim_inl,Sum.elim_inr,Pulse.read,ref_time] <;> decide

end
end FastLDMI.Global.Marked
