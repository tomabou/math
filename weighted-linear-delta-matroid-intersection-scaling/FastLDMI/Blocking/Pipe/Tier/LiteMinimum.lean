import FastLDMI.Blocking.Pipe.Tier.LiteProbe

/-! The two pieces of mask information needed in a speculative lane are the bitmap on the current band and the globally least member. -/

namespace FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite
open Finset LDMI Micro Arms.Dag Spool
open MM (Result)
open Control
noncomputable section
variable {I X Y K : Type} [LinearOrder I] [LinearOrder X] [Field K] [DecidableEq K]
    {T S L H U V : Finset I} {F Z : Finset X} {A B : I → I → K}
    {i j k : I} {a b e : X} {x y : I → K} {φ ψ : I → I}
    {o : Arms.Dag.Order I} {d : Arms.Dag.Order X} {c : Machine I X}
    {m n t u v : ℕ}

def lowest (U : Finset I) := if e : U.Nonempty then some (U.min' e) else none

theorem lowest_some (h : U.Nonempty) :
    lowest U = some (U.min' h) := dif_pos h

theorem lowest_iff : lowest U = some i ↔ Pipe.Minimal U i := by
  by_cases h : U.Nonempty
  · rw [lowest_some h,Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨min'_mem _ _,fun _ t => min'_le _ _ t⟩
    rintro ⟨p,y⟩
    exact le_antisymm (min'_le _ _ p) (y _ (min'_mem _ _))
  simp [not_nonempty_iff_eq_empty.mp h,lowest,Pipe.Minimal]

@[simp] theorem lowest_none : lowest U = none ↔ U = ∅ := by
  by_cases h : U.Nonempty
  · rw [lowest_some h];simp [h.ne_empty]
  simp [not_nonempty_iff_eq_empty.mp h,lowest]

def earlier : Option I → Option I → Option I
  | none,y => y
  | x,none => x
  | some i,some j => some (min i j)

@[simp] theorem earlier_none (t : Option I) : earlier t none = t := by cases t <;> rfl

theorem lower_union (U V : Finset I) :
    lowest (U ∪ V) = earlier (lowest U) (lowest V) := by
  cases h : lowest U with
  | none => simp [lowest_none.mp h,earlier]
  | some i =>
    cases q : lowest V with
    | none => simp [lowest_none.mp q,h]
    | some j =>
      obtain ⟨e,t⟩ := lowest_iff.mp h
      obtain ⟨f,s⟩ := lowest_iff.mp q
      apply lowest_iff.mpr
      constructor
      · rcases min_choice i j with w|w
        · rw [w];exact mem_union_left _ e
        rw [w];exact mem_union_right _ f
      exact fun _ m => (mem_union.mp m).elim
        (fun v => (min_le_left ..).trans (t _ v))
        (fun v => (min_le_right ..).trans (s _ v))

theorem assign (U : Finset I) (k : I) : (lowest U).getD k = pin U k := by
  unfold lowest pin;split <;> rfl

theorem lower_fiber (g : Scheme T H φ A) (p : i ∈ T) :
    lowest (fiber T φ i) = some (φ i) := by
  refine lowest_iff.mpr ⟨in_fiber.mpr ⟨(g.roots _ p).1,(g.roots _ p).2.1⟩,?_⟩
  intro a h
  rw [← (in_fiber.mp h).2]
  exact (g.roots _ (in_fiber.mp h).1).2.2

end
end FastLDMI.Blocking.Route.Pipe.Memo.Conveyor.Scalar.Lite

