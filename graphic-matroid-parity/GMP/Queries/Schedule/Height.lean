import GMP.Queries.Levels.Bits
import GMP.Outer.Scales
import GMP.Structures.Auto

/-!
# Computing the calendar exponents

All calendar data are ordinary indices. The loop doubles an
integer until it dominates the desired horizon.
-/

namespace GMP.Queries.Schedule

open GMP.Cost Levels
open Keys (Bit)

def logarithm (p : ℕ) : Run ℕ :=
  Cost.bind (repeatUntil p (Outer.doubleStep p) (1,0)) fun s => ret s.2

theorem logarithm_spec (p : ℕ) :
    (logarithm p).1 = height p ∧ (logarithm p).2 ≤ 5+9*height p := by
  have b : Nat.clog 2 p ≤ 0+p :=
    (Nat.clog_monotone 2 (show p ≤ 2*p by omega)).trans
      ((Outer.width_le p).trans (by omega))
  obtain ⟨out,time⟩ := Outer.double_from p p 0 0 (Nat.zero_le _) b
  rw [pow_zero] at out time
  simp only [logarithm,Cost.bind,repeatUntil,ret,height]
  exact ⟨out,by omega⟩

theorem logarithm_checked : Checked Bit logarithm := by
  have sweep := Greedy.checkedUntil (bound := fun z : ℕ => z)
    (body := fun i (z : ℕ) => Outer.doubleStep z i) .arg
    (Outer.checkedDouble (F := Bit) (top := fun z : ℕ => z) .arg)
  have m : Move Bit (fun z : ℕ => (z,(1,0))) := by certify_cost
  have q := Checked.pipe sweep (Checked.value (F := Bit)
    (show Move Bit (fun z : ℕ × ℕ × ℕ => z.2.2) from .comp .snd .snd))
  have r := Checked.input m q
  exact r

abbrev Packet := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ × ℕ

def packet (s : Frame) (L h : ℕ) : Packet :=
  ((s.C,s.k,s.length),s.top,s.step,L,h)

def read (p : Packet) : Frame :=
  ⟨p.1.1,p.1.2.1,p.2.1,p.2.2.1,p.1.2.2⟩

def form (C k p w ℓ : ℕ) : Frame := ⟨C,k,height p,stride w,ℓ⟩

abbrev Seed := (ℕ × ℕ × ℕ) × ℕ × ℕ × ℕ

def make (u layers : ℕ) (x : Seed) : Run Packet :=
  Cost.bind (logarithm x.2.1) fun t =>
  Cost.bind (Cost.add x.2.2.1 4095) fun y =>
  Cost.bind (Cost.div y 4096) fun a =>
  Cost.bind (Cost.mul x.2.2.1 (u*22)) fun b =>
  Cost.bind (Cost.add b ((2*digits u+1)*layers)) fun d =>
  Cost.bind (Cost.add d 4) fun h =>
  ret (x.1,t,a,x.2.2.2,h)

theorem make_checked (u layers : ℕ) : Checked Bit (make u layers) := by
  certify_cost [logarithm_checked]

theorem make_spec (C k p w ℓ L u layers : ℕ) :
    let y := make u layers ((C,k,ℓ),p,w,L)
    y.1 = packet (form C k p w ℓ) L (bitCount u layers w) ∧ y.2 ≤ 16+9*height p := by
  obtain ⟨a,b⟩ := logarithm_spec p
  simp only [make,Cost.bind,Cost.add,Cost.mul,Cost.div,ret,a]
  exact ⟨rfl,by omega⟩

end GMP.Queries.Schedule
