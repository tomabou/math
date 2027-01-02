import NR15.Root.Emission

/-! A uniform iterative controller for a bounded discrepancy
query. A descent stores the two old roots and the count on entry.
The old roots stay valid because the children have their own banks. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.RangeCheck
open NR53 NR15.Run NR15.Run.Forest Finset
variable {F : Type} [Field F] [DecidableEq F]

abbrev Job (F : Type) := (Shape × Grid F) × (ℕ × ℕ × F) × ℕ × ℕ
def span (x : Job F) := x.1.1.1
def pos (x : Job F) := x.1.1.2
def value (x : Job F) := x.1.2
def src (x : Job F) := x.2.1.1
def dst (x : Job F) := x.2.1.2.1
def factor (x : Job F) := x.2.1.2.2
def limit (x : Job F) := x.2.2.1
def cap (x : Job F) := x.2.2.2

abbrev Saved := Mem (ℕ × ℕ × ℕ)
abbrev Work := Bank × Saved × Stack
abbrev Frame (F : Type) := Job F × Work × ℕ × Bool

def start (x : Job F) (s : Work) (v : ℕ) : Frame F := (x,s,v,true)
def done (x : Job F) (s : Work) (v : ℕ) : Frame F := (x,s,v,false)

def join (s : Work) (v i j : ℕ) : Work :=
  (store s.1 v (merge (s.1 v) i j),s.2)
def emit (s : Work) (k : ℕ) : Work := (s.1,s.2.1,Stack.push s.2.2 k)
def save (s : Work) (v i j : ℕ) : Work :=
  (s.1,store s.2.1 v (i,j,s.2.2.1),s.2.2)

def agree (x : Job F) (v : ℕ) := decide (value x v (dst x) = factor x * value x v (src x))

def enter (x : Job F) (s : Work) (v i j : ℕ) : Frame F :=
  if s.2.2.1 = limit x then done x s v
  else if decide (i = j) && agree x v then done x s v
  else if span x ≤ v then
    if agree x v then done x (join s v i j) v
    else done x (emit s (pos x v-1)) v
  else start x (save s v i j) (2*v)

def leave (x : Job F) (s : Work) (v : ℕ) : Frame F :=
  let p := v / 2
  let d := s.2.1 p
  if 2*p = v then start x s (v+1)
  else if d.2.2 = s.2.2.1 then done x (join s p d.1 d.2.1) p
  else done x s p

def test (x : Frame F) := x.2.2.2 || decide (x.2.2.1 ≠ 1)
def next (x : Frame F) (i j : ℕ) :=
  if x.2.2.2 then enter x.1 x.2.1 x.2.2.1 i j else leave x.1 x.2.1 x.2.2.1

def req (x : Frame F) (i : ℕ) := ((x.2.1.1 x.2.2.1,i),cap x.1)

def step : Row (Frame F) (Frame F) := fun x y t =>
  test x = true ∧ 1 ≤ t ∧ ∃ i j, Lookup (req x (src x.1)) i t ∧
    Lookup (req x (dst x.1)) j t ∧ y = next x i j

set_option maxHeartbeats 1200000

theorem pay_step : Bill F (step (F:=F)) := by
  apply Bill.uniform
  intro I a b T h
  have bud : Budget T := fun i => (h i).2.1
  choose i j u v w using fun i => (h i).2.2
  let left := fun x : Frame F => req x (src x.1)
  let right := fun x : Frame F => req x (dst x.1)
  have p := ((show Fixed F left by unfold left; circuit).paid a bud).seq (paid_lookup.paid u)
  have q := ((show Fixed F right by unfold right; circuit).paid a bud).seq (paid_lookup.paid v)
  let op := fun x : Frame F × ℕ × ℕ => next x.1 x.2.1 x.2.2
  exact ((Paid.input.pair (p.pair q)).thenFixed
    (show Fixed F op by unfold op; circuit) bud).congr fun i => (w i).symm

theorem pay : Bill F (Stopped step (test (F:=F))) :=
  pay_step.stop (by circuit) (fun h => ⟨h.1,h.2.1⟩)

end NR15.Root.DNS.RangeCheck
