import FastLDMI.Global.Delivery.Mass

/-! # Filtering the active sources of a bucket and masking target coordinates -/

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Global.Delivery
open Finder Finder.Heavy Finder.Inventory Finder.Pressure Shear Pulse
noncomputable section

variable {V W K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype W] [DecidableEq W]
    {C D U : Finset V} {i j k : V} {u : W}
    {A B E : Matrix V W K} {q r : V → ℤ} {v : Axis V} {w : Axis W}
    {T : MM.Seed} {β γ M R m n a d e L : ℕ} {b : Bool}
    {x y : V → K} {p : ℤ}
variable {s t : Stage V K} {l r₀ z : Pack V K}
    {P Q : List (Shot V W K)} {S : Finset ℕ} {δ : Heavy.Band V K}

def tagOK (s : Shot V W K) (g : Tag) := do
  let b ← Pulse.fst s
  let y ← ref b.priority
  let x ← ref b.bucket
  let u ← Pulse.fst g
  let v ← Pulse.snd g
  let c ← Pulse.le x u
  let d ← Pulse.le u x
  let e ← Pulse.both c d
  let z ← Pulse.xor y v
  let f ← Pulse.neg z
  Pulse.both e f

theorem tag_val (s : Shot V W K) (g : Tag) : (tagOK s g).val = (key s.1 == g) := by
  apply Bool.eq_iff_iff.mpr
  simp only [tagOK,bind_val,Pulse.fst,Pulse.snd,ref_val,Pulse.le,Pulse.xor,
    Pulse.both_val,Pulse.neg_val,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,not_not,beq_iff_eq,key,Prod.mk.injEq]
  rcases g with ⟨u,v⟩
  simp [le_antisymm_iff]; tauto

theorem tag_time (s : Shot V W K) (g : Tag) : (tagOK s g).time ≤ 50 := by
  simp only [tagOK,bind_time,Pulse.fst,Pulse.snd,ref_time,Pulse.le,Pulse.xor,
    Pulse.both,Pulse.neg,test_time,ite_self]
  decide

def maskTo (v : Axis V) (C : Finset V) (x : V → K) :=
  tab v fun i => do
    let b ← bit C i
    Pulse.test b (fun _ => read x i) (fun _ => ref 0)

theorem maskTo_val (v : Axis V) (C : Finset V) (x : V → K) :
    (maskTo v C x).val = strip C x := by
  ext i
  simp [maskTo,tab_val,bind_val,test_val,bit,Pulse.read,strip]

theorem maskTo_time (v : Axis V) (C : Finset V) (x : V → K) :
    (maskTo v C x).time ≤ 4+v.len*(10+4) := by
  apply tab_le
  intro i
  simp only [bind_time,test_time,Pulse.read,bit,ref_time]
  split <;> decide

end
end FastLDMI.Global.Delivery
