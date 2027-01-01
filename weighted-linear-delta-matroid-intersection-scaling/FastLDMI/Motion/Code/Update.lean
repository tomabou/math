import FastLDMI.Motion.Code.Plan

/-!
# Explicit sparse transformation and price writes

Each new matrix entry requires at most four reads of the old matrix.
-/
open Matrix Sum Finset LDMI
open scoped Matrix
namespace FastLDMI.Motion.Code
open Polar Star Scan Micro Micro.Code
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]

theorem sparse (p : Decision V K) (B : Matrix V V K) (i j : V) :
    p.transformed B i j =
      B i j - p.rate j * B i (p.group j) -
        p.rate i * (B (p.group i) j - p.rate j * B (p.group i) (p.group j)) := by
  rw [Decision.form,Decision.column,Decision.column,Scan.col,Scan.col,sub_dotProduct,
    smul_dotProduct,smul_eq_mul,unit_dot,unit_dot,mulVec_sub,mulVec_smul]
  simp [unitVec,mulVec_single_one]

theorem sparse_outer (p : Decision V K) (B : Matrix V V K) (i j : V) :
    p.outer B i j =
      if p.group i = p.group j ∧ p.mode i = .full then 0 else p.transformed B i j := by
  simp only [Decision.outer,Decision.inside,sub_apply,of_apply]
  split <;> simp

abbrev Live (V K : Type) := Block V K × Decision V K
variable [DecidableEq K]

def coeff {A : Type} {n m : ℕ} {f : A → Decision V K} {z : A → V}
    (d : Axis V) (p : Micro.Code K n f) (i : Micro.Code K m z) :
    Micro.Code K (2*n+3*m+64) (fun x => (f x).rate (z x)) := by
  let v := ((p.group d i).index d i).branch (zero K _) (p.row d i)
  refine (v.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  change (if decide ((f x).group (z x) = z x) then 0 else (f x).row (z x)) = _
  simp [Decision.rate]

def four (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 512 (fun x : (Live V K × V) × V =>
      x.1.1.2.transformed x.1.1.1.2.1 x.1.2 x.2) := by
  let a := input K ((Live V K × V) × V)
  let b := a.first.first.first.last.first
  let p := a.first.first.last
  let i := a.first.last
  let j := a.last
  let ci := coeff d p i
  let cj := coeff d p j
  let u := p.group d i
  let v := p.group d j
  let r := (b.entry d d i j).sub (cj.mul (b.entry d d i v))
  let s := (b.entry d d u j).sub (cj.mul (b.entry d d u v))
  let y := r.sub (ci.mul s)
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  exact (sparse ..).symm

def updateB (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (640*(d.len+1)^2) (fun x : Live V K => x.2.outer x.1.2.1) := by
  let a := input K ((Live V K × V) × V)
  let p := a.first.first.last
  let i := a.first.last
  let j := a.last
  let b := ((p.group d i).index d (p.group d j)).conj ((p.mode d i).use (.isKind .full))
  let y := (tab d (tab d (b.branch (zero K _) (four d K)))).use .matrix
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; nlinarith
  intro x; ext i j
  change (if (decide (x.2.group i = x.2.group j) && decide (x.2.mode i = .full)) then
    0 else x.2.transformed x.1.2.1 i j) = _
  simp [sparse_outer]

def moves (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K 160 (fun x : Live V K × V => x.1.2.step x.1.1.1 x.2) := by
  let A := Live V K × V
  let m := (input K A).first.first.first
  let p := (input K A).first.last
  let i := right K (Live V K) V
  let u := p.mode d i
  let z := small K A 0 (by decide)
  let k := small K A 1 (by decide)
  let b := ((m.atIdx d i).index d i).branch k.sign k
  let c := ((p.group d i).index d i).branch k k.sign
  let y := (u.use (.isKind .off)).branch z ((u.use (.isKind .pin)).branch b c)
  refine (y.cap ?_).asFunction ?_
  · simp only [Atom.time]; omega
  intro x
  change (if decide (x.1.2.mode x.2 = .off) then (↑(0:ℕ) : ℤ) else
    if decide (x.1.2.mode x.2 = .pin) then
      (if decide (x.1.1.1 x.2 = x.2) then -↑(1:ℕ) else ↑(1:ℕ)) else
      (if decide (x.1.2.group x.2 = x.2) then ↑(1:ℕ) else -↑(1:ℕ))) = _
  cases e : x.1.2.mode x.2 <;> simp [Decision.step,e]

def updateQ (d : Axis V) (K : Type) [Field K] [DecidableEq K] :
    Micro.Code K (256*(d.len+1)) (fun x : Live V K × ℤ =>
      x.1.2.next x.1.1.1 x.1.1.2.2.2 x.2) := by
  let a := input K ((Live V K × ℤ) × V)
  let q := a.first.first.first.last.last.last
  let m := (a.first.first.pair a.last).seq (moves d K)
  let w := (q.atIdx d a.last).sum (a.first.last.times m)
  exact (tab d w).cap (by simp only [Atom.time]; omega)

end FastLDMI.Motion.Code
