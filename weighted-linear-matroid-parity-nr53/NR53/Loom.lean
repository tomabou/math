import NR53.Tagged
import NR53.TrayCost

/-! Scalar construction of all tokens. No copy of a physical
pivot is reserved per candidate. -/
set_option autoImplicit false
namespace NR53.Rack
open Finset Matrix Ordinary Skew Fan

section
variable {F I : Type}

/-- Shared axes, groups, pure pairs, units, physical rectangle,
shared-axis records, pure-pair positions, unit positions. -/
abbrev Loom (F : Type) := (ℕ × ℕ × ℕ × ℕ) × Grid F × Mem (ℕ × Bool × ℕ) × Mem ℕ × Mem ℕ

namespace Loom
variable (x : Loom F)
def a := x.1.1
def h := x.1.2.1
def c := x.1.2.2.1
def s := x.1.2.2.2
def ids := enumerate (fun j => (x.2.2.1 j).2.1) x.a
def b := x.ids.1
def k := x.b + x.h
def r := 2*x.k+x.s
def p := x.b+(x.h+(x.a+x.c))

theorem sized : Sized x.r x.p x.k := by
  constructor <;> simp only [r,p,k] <;> omega

def rowToken (i : ℕ) : Token :=
  if i < 2*x.b then
    let j := x.ids.2 (i/2)
    if i%2 = 0 then (true,(x.2.2.1 j).1) else (false,j)
  else if i < 2*x.k then (false,x.a+(i-2*x.b)) else (true,x.2.2.2.2 (i-2*x.k))

def colToken (i : ℕ) : Token :=
  let j := i/2-x.k
  if j < x.a then
    if i%2 = 0 then
      if (x.2.2.1 j).2.1 then (false,j) else (true,(x.2.2.1 j).1)
    else (false,x.a+(x.2.2.1 j).2.2)
  else (true,x.2.2.2.1 (i-2*x.k-2*x.a))

abbrev tray : Tray F :=
  ((x.r,x.p,x.k),x.2.1,tab (false,0) x.r x.rowToken,tab (false,0) (2*x.p) x.colToken)

def key : Key (Fin x.a) (Fin x.h) → ℕ
  | .inl (g,z) => x.a+(2*g.val+leg z)
  | .inr j => j.val

theorem key_inj : Function.Injective x.key := by
  rintro (⟨g,b⟩|j) (⟨k,c⟩|i) e
  · simp only [key,add_right_inj] at e
    have q : g.val = k.val ∧ b = c := by cases b <;> cases c <;> simp [leg] at e ⊢ <;> omega
    rw [Fin.ext q.1,q.2]
  · have := i.isLt; simp only [key] at e; omega
  · have := j.isLt; simp only [key] at e; omega
  · exact congrArg Sum.inr (Fin.ext e)

theorem row_token (i : Fin x.r) : x.tray.2.2.1 i.val = x.rowToken i.val :=
  tab_in _ _ i.isLt

theorem column_token (i : Fin x.p) (b : Bool) :
    x.tray.2.2.2 (2*i.val + leg b) = x.colToken (2*i.val + leg b) := by
  have u : 2*i.val + leg b < 2*x.p := by
    have := i.isLt; cases b <;> simp [leg]; omega
  exact tab_in _ _ u

end Loom

end

/-! Linear preparation cost followed by the rectangular fill. -/
section
variable {F I : Type} [Field F]
namespace Loom
variable [DecidableEq F] {X : Type*} {T : X → ℝ}

abbrev Header (F : Type) := Loom F × Ids

theorem fixed_rowToken : Fixed F (fun y : Header F × ℕ =>
    let i := y.2
    let x := y.1.1
    let b := y.1.2.1
    if i < 2*b then
      let j := y.1.2.2 (i/2)
      if i%2 = 0 then (true,(x.2.2.1 j).1) else (false,j)
    else if i < 2*(b+x.h) then (false,x.a+(i-2*b))
      else (true,x.2.2.2.2 (i-2*(b+x.h)))) := by
  have z := Fixed.var (F := F) (X := Header F × ℕ)
  have i := z.snd
  have x := z.fst.fst
  have b := z.fst.snd.fst
  have t := (Fixed.num 2).times b
  have r := (Fixed.num 2).times (b.inc x.fst.snd.fst)
  have j := z.fst.snd.snd.get (i.quot (.num 2))
  exact .by_test (i.lt t)
    (.by_test ((i.rem (.num 2)).eq (.num 0))
      ((Fixed.bit true).pair (x.snd.snd.fst.get j).fst) ((Fixed.bit false).pair j))
    (.by_test (i.lt r) ((Fixed.bit false).pair (x.fst.fst.inc (i.dec t)))
      ((Fixed.bit true).pair (x.snd.snd.snd.snd.get (i.dec r))))

theorem fixed_colToken : Fixed F (fun y : Header F × ℕ =>
    let i := y.2
    let x := y.1.1
    let k := y.1.2.1+x.h
    let j := i/2-k
    if j < x.a then
      if i%2 = 0 then
        if (x.2.2.1 j).2.1 then (false,j) else (true,(x.2.2.1 j).1)
      else (false,x.a+(x.2.2.1 j).2.2)
    else (true,x.2.2.2.1 (i-2*k-2*x.a))) := by
  have z := Fixed.var (F := F) (X := Header F × ℕ)
  have i := z.snd
  have x := z.fst.fst
  have k := z.fst.snd.fst.inc x.fst.snd.fst
  have t := x.fst.fst
  have j := (i.quot (.num 2)).dec k
  have a := x.snd.snd.fst.get j
  have c := (i.dec ((Fixed.num 2).times k)).dec ((Fixed.num 2).times t)
  exact .by_test (j.lt t)
    (.by_test ((i.rem (.num 2)).eq (.num 0))
      (a.snd.fst.branch ((Fixed.bit false).pair j) ((Fixed.bit true).pair a.fst))
      ((Fixed.bit false).pair (t.inc a.snd.snd)))
    ((Fixed.bit true).pair (x.snd.snd.snd.fst.get c))

theorem paid_tray (x : X → Loom F) (u : Budget T) (b : ∀ i, ((x i).r:ℝ) ≤ T i)
    (c : ∀ i, ((2*(x i).p:ℕ):ℝ) ≤ T i) :
    Paid F x (fun i => (x i).tray) T := by
  have z := Fixed.var (F := F) (X := Loom F)
  have y := Fixed.var (F := F) (X := Loom F × ℕ)
  have d := z.fst.fst.enumerate (y.fst.snd.snd.fst.get y.snd).snd.fst x u
    (fun i => le_trans (Nat.cast_le.mpr (show (x i).a ≤ 2*(x i).p by unfold p; omega))
      (c i))
  have j := (Paid.input (a := x)).pair d
  have h := Fixed.var (F := F) (X := Header F)
  have a := h.fst.fst
  have k := h.snd.fst.inc a.snd.fst
  have r := ((Fixed.num 2).times k).inc a.snd.snd.snd
  have p := h.snd.fst.inc (a.snd.fst.inc (a.fst.inc a.snd.snd.fst))
  have t := (Fixed.bit (F := F) (X := Header F) false).pair (.num 0)
  have m := j.seq (r.payTab t fixed_rowToken _ u b)
  have n := j.seq (((Fixed.num 2).times p).payTab t fixed_colToken _ u c)
  exact (j.thenFixed (r.pair (p.pair k)) u).pair
    (j.fst.snd.fst.pair (m.pair n))

theorem paid_array (x : X → Loom F) (u : Budget T)
    (l : ∀ i, ((x i).r:ℝ) ≤ T i ∧ ((2*(x i).p:ℕ):ℝ) ≤ T i ∧
      ((x i).r:ℝ)*(2*(x i).p:ℕ) ≤ T i) :
    Paid F x (fun i => program (x i).tray) T :=
  (paid_tray x u (fun i => (l i).1) (fun i => (l i).2.1)).seq (paid_program _ u l)

end Loom
end

end NR53.Rack
