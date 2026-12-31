import Rank2.UniformExtension.Trace

/-! Integer operations and construction of arrays in the direct run. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM
variable {n w : ℕ} {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {s : Spectrum n K L} {A B C : Shape} {Y : Yield}

namespace Traces

theorem plus {p q : Tape A (.one .index)} (hp : Traces s w p) (hq : Traces s w q) :
    Traces s w (p.plus q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ x u a.valid (a.keep hx)
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*q.size+8+8) ?_).widen (by omega)
  refine b.follow (b':=8) (Check.simple b.valid ?_)
  intro i hi
  exact congrArg₂ Nat.add (b.keep a.keepVal i hi) (b.keepVal i hi)

theorem minus {p q : Tape A (.one .index)} (hp : Traces s w p) (hq : Traces s w q) :
    Traces s w (p.minus q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ x u a.valid (a.keep hx)
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*q.size+8+8) ?_).widen (by omega)
  refine b.follow (b':=8) (Check.simple b.valid ?_)
  intro i hi
  exact congrArg₂ Nat.sub (b.keep a.keepVal i hi) (b.keepVal i hi)

theorem le {p q : Tape A (.one .index)} (hp : Traces s w p) (hq : Traces s w q) :
    Traces s w (p.le q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ x u a.valid (a.keep hx)
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*q.size+8+8) ?_).widen (by omega)
  refine b.follow (b':=8) (Check.simple b.valid ?_)
  intro i hi
  exact congrArg₂ (fun a b : ℕ => decide (a ≤ b)) (b.keep a.keepVal i hi) (b.keepVal i hi)

variable {d : ℕ}

theorem fetch {p : Tape A (.one (.arr d B))} (hp : Traces s w p) (j : Fin d) :
    Traces s w (p.fetch j) := by
  intro E x u he hx
  have a := hp E x u he hx
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=8) ?_).widen (by omega)
  exact Check.simple a.valid (fun i hi => a.keepVal i hi j)

omit [DecidableEq K] [DecidableEq L] in
theorem pushed {i : Fin n} {x : Repr n K (.arr d B)} {a : Repr n K B}
    {z : Shape.V L (.arr d B)} {b : B.V L}
    (hx : Linked s i (.arr d B) x z) (ha : Linked s i B a b) :
    Linked s i (.arr (d+1) B) (x.push a) (z.push b) := by
  intro j
  cases j using Fin.lastCases with
  | last =>
    change Linked s i B (x.push a)[d] (z.push b)[d]
    rw [Vector.getElem_push_eq,Vector.getElem_push_eq]
    exact ha
  | cast j =>
    change Linked s i B (x.push a)[j.val] (z.push b)[j.val]
    rw [Vector.getElem_push_lt j.isLt,Vector.getElem_push_lt j.isLt]
    exact hx j

theorem snoc {p : Tape A (.rows d B)} {q : Tape A (.one B)}
    (hp : Traces s w p) (hq : Traces s w q) : Traces s w (p.snoc q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ x u a.valid (a.keep hx)
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*q.size+8+8) ?_).widen (by omega)
  refine b.follow (b':=8) ?_
  exact Check.simple b.valid (fun i hi => pushed (b.keep a.keepVal i hi) (b.keepVal i hi))

theorem tab {p : Tape A (.rows d B)} (hp : Traces s w p) : Traces s w p.tab := by
  intro E x u he hx
  have a := hp E x u he hx
  rw [run,Tape.size]
  simp only [Tape.exec]
  exact a.attach.widen (by omega)

end Traces
end Rank2.UniformExtension.Virtual
