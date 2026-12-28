import GMP.Queries.Epoch.Program

/-!
# The terminal program and its snapshot rules
-/

namespace GMP.Queries.Epoch

open GMP.Cost Stack Keys.Index
open Keys (Bit)

structure Last (X V Z Y : Type) (q : Quote) where
  blank : X
  template : Leaf.Template X Z V
  test : Keys.Test V Y
  width : Z → Run (Z × ℕ)
  shift : Z → Run Z
  encode : Z → Run (Z × Y)
  raw : Scalar Bit X
  labels : Checked Bit template
  works : Works test q.rate
  bits : Checked Bit width
  step : Checked Bit shift
  keys : Checked Bit encode
  scalar : Scalar Bit Y
  charges : GMP.Structures.Poly q.pay

variable {X V Z Y W : Type} {q : Quote}
  {L : Protocol W X Z} {m h B A T : ℕ}

def Last.program (v : Last X V Z Y q) : Program X Z :=
  ⟨State,Y,Leaf.machine v.blank v.template v.test v.width v.shift,v.encode,q.bottom,
    Leaf.machine_checked v.raw v.labels v.works v.bits v.step _,v.keys,v.scalar,
    Moderate.bottom ⟨v.works.poly,v.charges⟩⟩

structure Exact (v : Last X V Z Y q) (L : Protocol W X Z) (h : ℕ)
    (g : W → X → V) : Prop where
  bits : ∀ {u z P}, L.active u z P → (v.width z).1 = (z,h) ∧ (v.width z).2 ≤ q.pay h
  labels : ∀ {u z P}, L.active u z P → Leaf.Produces v.template z (g u) (q.pay h)
  query : ∀ {u z P r}, L.query u z P r →
    (v.encode z).1.1 = z ∧ (v.encode z).2 ≤ q.pay h ∧
    Leaf.Exact v.test h P (g u) (v.encode z).1.2 r
  step : ∀ {u u' z z' P}, L.next u u' z z' P →
    (v.shift z).1 = z' ∧ (v.shift z).2 ≤ q.pay h

def Exact.supports {v : Last X V Z Y q} {g : W → X → V} (a : Exact v L h g)
    (n : m ≤ B) (t : T ≤ B) (p : 0 < B) (b : 0 < A) :
    Supports v.program L m h B A T 1 := by
  refine ⟨q.base h m,fun u => Leaf.status m h (q.pay h) (q.pay h) (q.rate h) v.test (g u),
    q.terminal h n t p b,rfl,fun _ => rfl,fun _ _ => rfl,fun _ => rfl,?_,?_,?_⟩
  · intro u z P act
    exact usable (Leaf.runs (a.labels act) v.works (a.bits act).1 (a.bits act).2 m P)
  · intro u z P r hit
    obtain ⟨e,c,k⟩ := a.query hit
    refine ⟨e,?_,Leaf.answers v.works k _ _ _ _⟩
    change (v.encode z).2 ≤ q.bottom h
    unfold Quote.bottom
    dsimp
    omega
  · intro u u' z z' P step
    obtain ⟨_,old,fresh⟩ := L.after step
    exact Leaf.advances (a.labels old) (a.labels fresh) v.works
      (a.step step).1 (a.step step).2 P m h (q.pay h)

end GMP.Queries.Epoch
