import NR15.Root.Cell

/-! Combining two numerical demand records and charging the lighter
list and the new discrepancies. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS
open NR53 NR15.Run Finset
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {i j : I} {S T C D M : Finset I} {e : I → ℕ}
  {t : Trial K L} {a : I → Finset I} {p q : Option I}

abbrev Report := Bool × Stack
def Report.Valid (t : Trial K L) (e : I → ℕ) (p q : Option I) (g : Report) :=
  ∃ D, CompareOpt t p q g.1 D ∧ Stack.Names e g.2 D

def blank : Report := (true,Stack.zero)

theorem Report.left : Report.Valid t e none q blank := by
  refine ⟨∅,?_,Stack.empty _⟩
  cases q <;> simp [CompareOpt,blank]

theorem Report.right : Report.Valid t e p none blank := by
  refine ⟨∅,?_,Stack.empty _⟩
  cases p <;> simp [CompareOpt,blank]

namespace Cell
variable {x y : Cell} {g : Report}

def head (x y : ℕ) := if x = 0 then y else x
def combine (x y : Cell) (g : Report) : Cell :=
  (g.1,head x.2.1 y.2.1, Stack.cat (Stack.cat x.2.2 y.2.2) g.2)

@[simp] theorem head_code (e : I → ℕ) (p q : Option I) :
    head (code e p) (code e q) = code e (winner p q) := by
  cases p <;> simp [head,code,winner]

theorem Rep.combine (u : Rep t a e C x p) (v : Rep t a e D y q) (m : x.1 = true)
    (n : y.1 = true) (z : Report.Valid t e p q g)
    (r : t.Forces C D) (s : t.Forces D C) :
    Rep t a e (C ∪ D) (Cell.combine x y g) (winner p q) := by
  obtain ⟨j,M,b,h,k⟩ := u
  obtain ⟨l,N,c,f,w⟩ := v
  obtain ⟨V,d,g⟩ := z
  rw [m] at b
  rw [n] at c
  refine ⟨by simp [Cell.combine,j,l],_,b.merge c r s d,(h.cat f).cat g,?_⟩
  intro _ i b y u
  rcases mem_union.mp b with e|e
  · have := k m i e u
    simp only [mem_union] at *
    tauto
  have := w n i e u
  simp only [mem_union] at *
  tauto

@[simp] theorem comb_len (x y : Cell) (g : Report) :
    (combine x y g).2.2.1 = x.2.2.1 + y.2.2.1 + g.2.1 := by
  simp [combine]

abbrev Input := Cell × Cell × Report

def Join : Row Input Cell := fun i y t =>
  y = combine i.1 i.2.1 i.2.2 ∧ 1 ≤ t ∧ (i.2.1.2.2.1:ℝ) ≤ t ∧ (i.2.2.2.1:ℝ) ≤ t

theorem pay_join : Bill F Join := by
  apply Bill.uniform
  intro I a b T h
  have bud : Budget T := fun i => (h i).2.1
  have u := Paid.input (F:=F) (a:=a) (T:=T)
  have k := (u.fst.snd.snd.pair u.snd.fst.snd.snd).seq (Stack.bill.paid
    (b:=fun i => Stack.cat (a i).1.2.2 (a i).2.1.2.2) fun i =>
      ⟨rfl,bud i,(h i).2.2.1⟩)
  have g := (k.pair u.snd.snd.snd).seq (Stack.bill.paid
    (b:=fun i => (combine (a i).1 (a i).2.1 (a i).2.2).2.2) fun i =>
      ⟨rfl,bud i,(h i).2.2.2⟩)
  let f := fun z : Input => head z.1.2.1 z.2.1.2.1
  exact (u.snd.snd.fst.pair (((show Fixed F f by unfold f; circuit).paid a bud).pair g)).congr
    fun i => (h i).1.symm

end Cell
end NR15.Root.DNS
