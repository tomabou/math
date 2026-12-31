import Rank2.UniformExtension.Engine

/-! Composition of the direct simulation. -/
set_option autoImplicit false
namespace Rank2.UniformExtension.Virtual
open UniformMM

variable {n w : ℕ} {K L : Type} [Field K] [Field L] [DecidableEq K] [DecidableEq L]
    {s : Spectrum n K L} {A B C : Shape} {Y : Yield}

def Traces (s : Spectrum n K L) (w : ℕ) (p : Tape A Y) : Prop :=
  ∀ (E : State n K) (x : Repr n K A) (u : Fin n → A.V L),
    s.Valid (graph E) → Follows s E A x u →
    Check s (tariff n w) (Link s Y.shape) E (run n K p x)
      (fun i => p.exec (fun _ => 0) (u i)) (64*p.size)

namespace Traces
variable {p : Tape A (.one B)}

theorem seq {q : Tape B (.one C)} (hp : Traces s w p) (hq : Traces s w q) :
    Traces s w (p.seq q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ _ _ a.valid a.keepVal
  rw [run,Tape.size]
  simp only [Tape.exec]
  exact (a.follow b).widen (by omega)

theorem keep {q : Tape (.pair A B) (.one C)} (hp : Traces s w p) (hq : Traces s w q) :
    Traces s w (p.keep q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ (x,(run n K p x E).val.2) (fun i => (u i,(p.exec (fun _ => 0) (u i)).val))
    a.valid (fun i hi => ⟨a.keep hx i hi,a.keepVal i hi⟩)
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*q.size) ?_).widen (by omega)
  exact b

theorem pair {q : Tape A (.one C)} (hp : Traces s w p) (hq : Traces s w q) :
    Traces s w (p.pair q) := by
  intro E x u he hx
  have a := hp E x u he hx
  have b := hq _ x u a.valid (a.keep hx)
  rw [run,Tape.size]
  simp only [Tape.exec]
  refine (a.follow (b':=64*q.size+8+8) ?_).widen (by omega)
  refine b.follow (b':=8) ?_
  exact Check.simple b.valid (fun i hi => ⟨b.keep a.keepVal i hi,b.keepVal i hi⟩)

end Traces
end Rank2.UniformExtension.Virtual
