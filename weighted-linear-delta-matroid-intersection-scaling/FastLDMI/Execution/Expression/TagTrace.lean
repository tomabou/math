import FastLDMI.Execution.Expression.Ring

/-! Scalar address conversion, equality and dispatch never emit field tests or division. -/

namespace FastLDMI.Steps
open Numeric Numeric.Entry Numeric.Entry.Code Evaluation
variable {K A B C I V T : Type} [Field K] {m n k : ℕ} {f : A → B}

theorem entryCompare_ring (k : Key I) (x y : I) : RingTrace (entryCompare k x y) := by
  unfold RingTrace
  induction k with
  | ix => rfl
  | sum a b u v =>
    cases x <;> cases y <;> simp [entryCompare,ringEvent,u,v]

theorem entrySame_ring (k : Key I) {a b : Evaluation I} (u : RingTrace a) (v : RingTrace b) :
    RingTrace (entrySame k a b) := by
  have h := entryCompare_ring k a.value b.value
  unfold RingTrace at *
  simp only [entrySame,List.all_append,u,v,h,Bool.and_self]

theorem entryUnpack_ring (x : Fin (m+n)) : RingTrace (entryUnpack x) := by
  unfold entryUnpack
  split <;> rfl

theorem entryEither_ring {p : Evaluation (A ⊕ B)} {q : A → Evaluation C}
    {r : B → Evaluation C} (h : RingTrace p)
    (a : ∀ i, RingTrace (q i)) (b : ∀ i, RingTrace (r i)) :
    RingTrace (entryEither p q r) := by
  unfold RingTrace at *
  cases eq : p.value <;> simp [entryEither,h,eq,a,b,ringEvent]

end FastLDMI.Steps
