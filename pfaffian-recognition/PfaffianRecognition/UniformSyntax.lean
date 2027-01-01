import ModelPoly
import ModelMachine

/-!
# One instruction tree for all dimensions

Erase the type indices of a binary program. The remaining tree retains
every instruction, operand, counter bound, and complete address layout.
A uniform family has one finite tree with each number supplied by a fixed
header expression. In particular the opcodes and control flow cannot
depend on any input-size-specific advice.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank

inductive Op where
  | arg | fst | snd | absent | present | bit (b : Bool) | literal | index | val
  | num (o : NumOp) | cmp (o : CmpOp) | eqIndex | read | getM
  | zero | one | unary (o : UnOp) | binary (o : BinOp) | isZero
  | closed | seq | two | three | branch | optCase | tab | mat | scan | fold | loop
  | fin | prod | opt

inductive Tree where
  | tag (o : Op)
  | nat (n : ℕ)
  | pair (p q : Tree)

def layout {ι : Type} (l : Layout ι) : Tree := by
  induction l with
  | fin n => exact .pair (.tag .fin) (.nat n)
  | prod _ _ a b => exact .pair (.tag .prod) (.pair a b)
  | opt _ a => exact .pair (.tag .opt) a

def erase {K X Y : Type} (c : Code K X Y) : Tree := by
  induction c with
  | arg => exact .tag .arg
  | fst => exact .tag .fst
  | snd => exact .tag .snd
  | absent => exact .tag .absent
  | present => exact .tag .present
  | bit b => exact .tag (.bit b)
  | literal n => exact .pair (.tag .literal) (.nat n)
  | @index _ n i => exact .pair (.tag .index) (.pair (.nat n) (.nat i.val))
  | val => exact .tag .val
  | num o => exact .tag (.num o)
  | cmp o => exact .tag (.cmp o)
  | @eqIndex _ l => exact .pair (.tag .eqIndex) (layout l.layout)
  | @read _ _ l => exact .pair (.tag .read) (layout l.layout)
  | @getM _ _ _ l r => exact .pair (.tag .getM) (.pair (layout l.layout) (layout r.layout))
  | zero => exact .tag .zero
  | one => exact .tag .one
  | unary o => exact .tag (.unary o)
  | binary o => exact .tag (.binary o)
  | isZero => exact .tag .isZero
  | closed _ p => exact .pair (.tag .closed) p
  | seq _ _ p q => exact .pair (.tag .seq) (.pair p q)
  | two _ _ _ p q r => exact .pair (.tag .two) (.pair p (.pair q r))
  | three _ _ _ _ p q r s => exact .pair (.tag .three) (.pair p (.pair q (.pair r s)))
  | branch _ _ _ p q r => exact .pair (.tag .branch) (.pair p (.pair q r))
  | optCase _ _ _ p q r => exact .pair (.tag .optCase) (.pair p (.pair q r))
  | @tab _ _ _ _ l _ p => exact .pair (.tag .tab) (.pair (layout l.layout) p)
  | @mat _ _ _ _ _ _ l r _ p =>
    exact .pair (.tag .mat) (.pair (layout l.layout) (.pair (layout r.layout) p))
  | @scan _ _ _ _ l _ p => exact .pair (.tag .scan) (.pair (layout l.layout) p)
  | @fold _ _ _ l _ _ _ p q r =>
    exact .pair (.tag .fold) (.pair (layout l.layout) (.pair p (.pair q r)))
  | loop n _ _ p q => exact .pair (.tag .loop) (.pair (.nat n) (.pair p q))

inductive Recipe where
  | tag (o : Op)
  | nat (h : Header Dim)
  | pair (p q : Recipe)

def Recipe.run (d : Dim) : Recipe → Outcome Tree
  | .tag o => .tick (.tag o)
  | .nat h =>
    let v := h.run d
    v.follow (.tick (.nat v.value))
  | .pair p q =>
    let a := p.run d
    let b := q.run d
    (a.follow b).follow (.tick (.pair a.value b.value))

def Uniform (f : Dim → Tree) : Prop :=
  ∃ (p : Recipe) (T : Polynomial ℕ), ∀ d, (p.run d).value = f d ∧
    (p.run d).steps + (p.run d).peak ≤ T.eval d.size

theorem Uniform.tag (o : Op) : Uniform (fun _ => .tag o) :=
  ⟨.tag o,Polynomial.C 1,fun _ => ⟨rfl,by simp [Recipe.run,Outcome.tick]⟩⟩

theorem Uniform.pair {p q : Dim → Tree} (hp : Uniform p) (hq : Uniform q) :
    Uniform (fun d => .pair (p d) (q d)) := by
  obtain ⟨a,A,ha⟩ := hp
  obtain ⟨b,B,hb⟩ := hq
  refine ⟨.pair a b,A+B+Polynomial.C 1,fun d => ?_⟩
  obtain ⟨x,y⟩ := ha d
  obtain ⟨u,v⟩ := hb d
  simp only [Recipe.run,Outcome.follow,Outcome.tick,x,u,Polynomial.eval_add,
    Polynomial.eval_C,true_and]
  omega

theorem Uniform.nat {f : Dim → ℕ} (h : PBound Dim.size f) :
    Uniform (fun d => .nat (f d)) := by
  obtain ⟨a,A,ha⟩ := h
  refine ⟨.nat a,A+Polynomial.C 1,fun d => ?_⟩
  obtain ⟨x,y⟩ := ha d
  simp only [Recipe.run,Outcome.follow,Outcome.tick,x,Polynomial.eval_add,Polynomial.eval_C,true_and]
  omega

end Pfaffian.Template
