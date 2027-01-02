import NR15.WP.Fit

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

namespace Front
open WP.Union

open Stack
variable {s₀ s₁ s₂ : State F X} {job : Job F} {w₀ : Word F X} {d₁ : Queue F} {m₀ : Msg F}
  {result : Measure.Answer F} {l₀ l₁ l₂ : List (Job F)}

variable {mode : Mode X} {ρ K : ℝ} {bound : Rate (State F X)}
  {y₁ y₂ : Z × Hub F}

variable {g : Book R V A sens} {u₀ u₁ u₂ : ℕ}
def standing (g : Book R V A sens) (s : State F X) := leaders g.domain (minId s)
def live (g : Book R V A sens) (s : State F X) := (standing g s).card

structure Advance (g : Book R V A sens) (s t : State F X) (u : ℕ) : Prop where
  start : Fit g s
  finish : Fit g t
  grow : Coarsens g.domain (minId s) (minId t)
  keep : ∀ i ∈ g.domain, u ≤ minId s i → minId t i = minId s i

namespace Advance
theorem refl (e : Fit g s₀) (u) : Advance g s₀ s₀ u :=
  ⟨e,e,fun _ _ _ _ => id,fun _ _ _ => rfl⟩

theorem up (e : Advance g s₀ s₁ u) (h : u ≤ m) : Advance g s₀ s₁ m :=
  {e with keep := fun i w t => e.keep i w (h.trans t)}

theorem chain (e : Advance g s₀ s₁ u) (f : Advance g s₁ s₂ u) :
    Advance g s₀ s₂ u := by
  refine ⟨e.start,f.finish,e.grow.trans f.grow,?_⟩
  intro i w t
  have h := e.keep i w t
  exact (f.keep i w (h.symm ▸ t)).trans h

theorem stable (e : Advance g s₀ s₁ u) (l : i ∈ g.domain) :
    minId s₁ (minId s₀ i) = minId s₁ i := e.grow.apply e.start.heads l

theorem seen (e : Advance g s₀ s₁ u) (l : i ∈ g.domain) (w : j ∈ g.domain)
    (z : label s₀ i = label s₀ j) : label s₁ i = label s₁ j :=
  (e.finish.labels l w).mpr (e.grow _ l _ w ((e.start.labels l w).mp z))

theorem sealed (e : Advance g s₀ s₁ u) (l : Chief g s₀ i) (v : u ≤ i) :
    Chief g s₁ i := ⟨l.mem,(e.keep _ l.mem (l.fixed.symm ▸ v)).trans l.fixed⟩

theorem sub (e : Advance g s₀ s₁ u) : standing g s₁ ⊆ standing g s₀ :=
  e.grow.sub e.start.heads e.finish.heads

theorem loss (e : Advance g s₀ s₁ u) : live g s₁ ≤ live g s₀ :=
  card_le_card e.sub

theorem falls (e : Advance g s₀ s₁ u) (l : Chief g s₀ i) (v : minId s₁ i ≠ i) :
    live g s₁ < live g s₀ := by
  apply card_lt_card
  exact ⟨e.sub,fun r => v (((Chief.equiv e.finish).mpr (r ((Chief.equiv e.start).mp l))).fixed)⟩

theorem link (e : Fit g s₀) (a : i ∈ g.domain) (b : j ∈ g.domain)
    (x : i < u) (y : j < u) : Advance g s₀ (merge s₀ i j) u := by
  refine ⟨e,e.merge a b,e.coarser a b,?_⟩
  intro k z v
  have h := e.heads.low _ a
  have r := e.heads.low _ b
  rw [e.alias a b z,ite_eq_right (by omega)]
end Advance

/-- After an expansion the locked ticket is precisely the new loss
in the closing step. -/
theorem closed (e : Advance g s₀ s₁ i) (a : Chief g s₀ i) (b : Chief g s₀ j)
    (l : j < i) : Advance g s₀ (merge s₁ i j) (i+1) ∧
    minId (merge s₁ i j) i = minId (merge s₁ i j) j ∧
    minId (merge s₁ i j) i < i ∧ live g (merge s₁ i j) < live g s₁ := by
  have r := Advance.link e.finish a.mem b.mem (Nat.lt_succ_self i) (Nat.lt_succ_of_lt l)
  have v := e.sealed a le_rfl
  have h : minId (merge s₁ i j) i = minId s₁ j := by
    rw [e.finish.alias a.mem b.mem a.mem,ite_eq_left (.inl rfl),v.fixed,
      min_eq_right ((e.finish.heads.low _ b.mem).trans l.le)]
  have y : minId (merge s₁ i j) i < i := h ▸ (e.finish.heads.low _ b.mem).trans_lt l
  refine ⟨(e.up (Nat.le_succ i)).chain r,?_,y,r.falls v y.ne⟩
  rw [e.finish.alias a.mem b.mem a.mem,e.finish.alias a.mem b.mem b.mem,
    ite_eq_left (.inl rfl),ite_eq_left (.inr rfl)]

end Front
end NR15.WP
