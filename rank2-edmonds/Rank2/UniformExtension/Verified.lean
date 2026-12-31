import Rank2.UniformExtension.Elements
import Rank2.UniformExtension.Branching

/-! Every finite first-order program has a direct interpretation. Neither
a circuit expansion nor an external tree of branch choices is required. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM
variable {n w : ℕ} {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {s : Spectrum n K L} {A B C : Shape} {Y : Yield}

theorem verified (hc : Extension.Correct s w (panels n).gates) (p : Tape A Y) :
    Traces s w p := by
  induction p with
  | seq _ _ a b => exact a.seq b
  | pair _ _ a b => exact a.pair b
  | keep _ _ a b => exact a.keep b
  | isZero _ a => exact a.isZero hc
  | op o _ _ a b => exact a.op hc b o
  | cond _ _ _ a b c => exact a.cond b c
  | plus _ _ a b => exact a.plus b
  | minus _ _ a b => exact a.minus b
  | le _ _ a b => exact a.le b
  | fetch _ i a => exact a.fetch i
  | snoc _ _ a b => exact a.snoc b
  | tab _ a => exact a.tab
  | zero =>
    intro E x u he hx
    exact (checked_lit hc he false).widen (by rw [Tape.size];decide)
  | one =>
    intro E x u he hx
    exact (checked_lit hc he true).widen (by rw [Tape.size];decide)
  | arg =>
    intro E x u he hx
    rw [run,Tape.size]
    exact (Check.simple he (t:=_) (fun i hi => hx i hi)).widen (by decide)
  | fst =>
    intro E x u he hx
    rw [run,Tape.size]
    exact (Check.simple he (t:=_) (fun i hi => (hx i hi).1)).widen (by decide)
  | snd =>
    intro E x u he hx
    rw [run,Tape.size]
    exact (Check.simple he (t:=_) (fun i hi => (hx i hi).2)).widen (by decide)
  | nil =>
    intro E x u he hx
    rw [run,Tape.size]
    exact (Check.simple he (t:=_) (fun _ _ i => Fin.elim0 i)).widen (by decide)
  | flag | number =>
    intro E x u he hx
    rw [run,Tape.size]
    refine Check.widen (b:=8) (Check.simple he ?_) (by decide)
    exact fun _ _ => rfl

theorem execute (hc : Extension.Correct s w (panels n).gates) (p : Emit A B)
    {E : State n K} {x : Repr n K A} {u : Fin n → A.V L}
    (he : s.Valid (graph E)) (hx : Follows s E A x u) :
    let r := run n K p.tape x E
    ∃ i, s.Live (graph E) i ∧
      Linked s i B r.val.2 (p.tape.exec (fun _ => 0) (u i)).val ∧
      p.work + r.work ≤ 65*p.work + tariff n w*(p.tape.exec (fun _ => 0) (u i)).work := by
  have h := verified hc p.tape E x u he hx
  obtain ⟨i,hi⟩ := h.valid.ex
  obtain ⟨hl,ha,hb⟩ := h.trace i hi
  exact ⟨i,hl,ha,by have := p.covered; omega⟩

end Rank2.UniformExtension.Virtual
