import NR15.Run.Access

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Flow
variable {S : Type} {B i j a m : ℕ}
  {xs ys zs ws : List X} {buf arr : Mem X}
  {s u v : S} {z : X}


open Pipe
abbrev Seat (S X : Type) := ℕ × S × ℕ × Mem X
abbrev Work (S X : Type) := Row ((ℕ × S) × Mem X) (S × ℕ × Mem X)

def want (e : Seat S X × ℕ) := decide (0 < e.2) && decide (e.1.2.2.1 < e.1.1)
def join (e : Seat S X × ℕ) (q : Mem X) :=
  let n := e.1.2.2.1
  let r := e.1.2.2.2
  if want e then
    (n+e.1.1,tab (r 0) (n+e.1.1) (extend r n q))
  else (n,r)

def check : Pipe.Open (Seat S X) := fun e t c =>
  t = want e ∧ 1 ≤ c

def move (run : Work S X) : Advance (Seat S X) (Mem X) :=
  fun z y t =>
    let e := z.1
    let h := join e z.2
    (h.1:ℝ) ≤ 2*t ∧ 1 ≤ t ∧
    ∃ u : S, ∃ c : ℕ, run ((e.1.1,e.1.2.1),h.2) (u,c,y.2) t ∧
      y.1 = (e.1.1,u,h.1-c,tail h.2 h.1 c)

theorem fixed_want : Fixed F (want (S:=S) (X:=X)) := by circuit
theorem check_code : Bill F (check (S:=S) (X:=X)) :=
  Bill.fit want fixed_want fun h => ⟨h.1.symm,h.2⟩

variable {r : Work S X} {T : I → ℝ} {a₀ : I → (Seat S X × ℕ) × Mem X}

theorem pay_join (b : Budget T)
    (l : ∀ i, ((join (a₀ i).1 (a₀ i).2).1:ℝ) ≤ T i) :
    Paid F a₀ (fun i => join (a₀ i).1 (a₀ i).2) T := by
  let E := (Seat S X × ℕ) × Mem X
  have y := Fixed.var (F:=F) (X:=E)
  apply Paid.split b ((y.fst.seq fixed_want).paid a₀ b)
  · let J := {i // want (a₀ i).1 = true}
    have p : Fixed F (fun e : E => e.1.1.2.2.1+e.1.1.1) := by circuit
    have i : Fixed F (fun e : E => e.1.1.2.2.2 0) := by circuit
    have f : Fixed F (fun e : E × ℕ =>
        extend e.1.1.1.2.2.2 e.1.1.1.2.2.1 e.1.2 e.2) := by circuit
    have z (i : J) : ((a₀ i).1.1.2.2.1:ℝ) + (a₀ i).1.1.1 ≤ T i := by
      simpa [join,i.property] using l i
    exact ((p.paid _ (b.pull Subtype.val)).pair
      (p.payTab i f _ (b.pull Subtype.val) (fun j => by simpa using z j))).congr
        fun j => by simp [join,j.property]
  · exact (y.fst.fst.snd.snd.paid _ (b.pull Subtype.val)).congr
      fun j => by simp [join,j.property]

theorem move_code (w : Bill F r) : Bill F (move r) := by
  apply Bill.uniform
  intro I a b T m
  have o : Budget T := fun i => (m i).2.1
  have y := Paid.input (F:=F) (a:=a) (T:=T)
  have j := (pay_join (F:=F) (a₀:=a) (T:=fun i => 2*T i)
    (fun i => by linarith [o i]) (fun i => (m i).1)).grow (U:=T) 2 (by simp)
  choose s c h e using fun i => (m i).2.2
  have u := y.fst.fst
  have p := ((u.fst.pair u.snd.fst).pair j.snd).seq (w.paid h)
  have z := j.pair p.snd.fst
  have v := Fixed.var (F:=F) (X:=(ℕ × Mem X) × ℕ)
  have i := v.fst.fst.dec v.snd
  have l := Fixed.var (F:=F) (X:=((ℕ × Mem X) × ℕ) × ℕ)
  have f := l.fst.fst.snd.get (l.fst.snd.inc l.snd)
  have a₁ := (z.seq (i.payTab (v.fst.snd.get (.num 0)) f _
    (T:=fun i => 2*T i) (fun i => by linarith [o i])
    (fun i => (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (m i).1) |>.grow (U:=T) 2 (by simp)))
  exact ((u.fst.pair (p.fst.pair ((z.seq (i.paid _ o)).pair a₁))).pair p.snd.snd).congr
    fun i => Prod.ext (e i).symm rfl

theorem machine (w : Bill F r) : Bill F (request check (move r)) :=
  request_code check_code (move_code w) (fun h => h.2) (fun h => h.2.1)

end Flow

end NR15.Run
