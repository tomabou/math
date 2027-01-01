import FastLDMI.Blocking.Slots
import FastLDMI.Blocking.ChipOps

/-! Scalar pseudocode for a contact of two slots. Even the two-coordinate
products use only individual dense array reads and field instructions. -/
namespace FastLDMI.Blocking.Emit
open LDMI MM
variable {A B C D K X Y : Type} [Field K] [DecidableEq K] {n : ℕ}

open Chip
variable [DecidableEq X]


def direct (x : Axis X) (M : Chip K A (LDMI.Mat X K))
    (p q : Chip K A (Sparse.Equation X K)) : Chip K A K :=
  let a := M.read x p.left.left
  let b := M.read x p.right.left
  let f := fun r : Chip K A (X → K) =>
    ((r.read x q.left.left).times q.left.right).minus
      ((r.read x q.right.left).times q.right.right)
  (p.left.right.times (f a)).minus (p.right.right.times (f b))

def multiply (x : Axis X) (M : Chip K A (LDMI.Mat X K)) (u v : Chip K A (Word X K)) :
    Chip K A K :=
  u.opt zero (v.up.opt zero (direct x M.up.up snd.up snd))

def arrow (u : Chip K A (Option (Fin n))) (v : Chip K A (Fin n)) : Chip K A K :=
  u.opt zero ((snd.eqIdx v.up).branch one zero)

abbrev Sheet (X K : Type) (n : ℕ) := LDMI.Mat X K × ℤ ×
  (Fin n → Option (Fin n)) × (Fin n → ℤ) × (Fin n → X) × (Fin n → Word X K)

abbrev Probe (X K : Type) (n : ℕ) := Sheet X K n × Fin n × Fin n

def probe (x : Axis X) : Chip K (Probe X K n) K :=
  let a : Chip K (Probe X K n) (Sheet X K n) := fst
  let b : Chip K (Probe X K n) (Fin n × Fin n) := snd
  let i := b.left
  let j := b.right
  let M := a.left
  let D := a.right.left
  let out := a.right.right.left
  let g := a.right.right.right.left
  let key := a.right.right.right.right.left
  let v := a.right.right.right.right.right
  let force := (arrow (out.get i) j).minus (arrow (out.get j) i)
  let test := ((g.get i).addZ (g.get j)).eqZ D
  let body := multiply x M (v.get i) (v.get j)
  force.add (((key.get i).same x (key.get j)).branch zero (test.branch body zero))

def evaluation (s : Sheet X K n) : LDMI.Mat (Fin n) K :=
  Regions.scalar s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.1 s.2.2.2.2.2

omit [DecidableEq X] in
theorem arrow_run (u : Chip K A (Option (Fin n))) (v : Chip K A (Fin n)) (z : A) :
    (arrow u v).val z = if u.val z = Option.some (v.val z) then 1 else 0 := by
  simp only [arrow,Chip.opt,Chip.up,Chip.branch,Chip.eqIdx,Chip.same,Chip.op,
    Chip.pair,Chip.via,Chip.fst,Chip.snd,Chip.atom,Chip.zero,Chip.one,decide_eq_true_eq]
  cases u.val z <;> simp

omit [DecidableEq X] in
theorem multiply_run (x : Axis X) (M : Chip K A (LDMI.Mat X K))
    (u v : Chip K A (Word X K)) (z : A) :
    (multiply x M u v).val z = Word.kernel (M.val z) (u.val z) (v.val z) := by
  simp only [multiply,Chip.opt,Chip.up,Chip.via,Chip.fst,Chip.atom]
  cases u.val z <;> cases v.val z <;> rfl

theorem probe_run (x : Axis X) (s : Sheet X K n) (i j : Fin n) :
    ((probe x).run (s,i,j)).value = evaluation s i j := by
  rw [Chip.value]
  simp only [probe,Chip.add,Chip.minus,Chip.branch,Chip.eqZ,Chip.addZ,Chip.same,
    Chip.get,Chip.read,Chip.op,Chip.left,Chip.right,Chip.via,Chip.pair,Chip.fst,Chip.snd,
    Chip.atom,Chip.zero,arrow_run,multiply_run,evaluation,Regions.scalar,decide_eq_true_eq]

set_option maxRecDepth 8000 in
theorem probe_le (x : Axis X) (p : Probe X K n) : ((probe x).run p).cost ≤ 1500 := by
  apply (Chip.cost ..).trans
  simp only [probe,arrow,multiply,direct,Chip.cap,Chip.pair,Chip.via,Chip.op,Chip.read,Chip.same,Chip.get,
      Chip.eqIdx,Chip.left,Chip.right,Chip.fst,Chip.snd,Chip.up,Chip.atom,
      Chip.zero,Chip.one,Chip.times,Chip.add,Chip.minus,Chip.eqZ,Chip.addZ,
      Chip.branch,Chip.opt,Wire.cap,Op.work]
  decide

end FastLDMI.Blocking.Emit
