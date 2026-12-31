import NR53.Signal

/-! Static one-source search. A group is named by its remaining
passive coordinate. Its time is the first contact with any of its
original parts. The zero time denotes an untouched part. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Skew.Hubs
open Matrix Finset Classical
variable {F I U H : Type} [Field F] [Fintype I] [DecidableEq I]
  [Fintype U] {D : Family F I U} (R : Hubs D H)

structure Cell (F I : Type) where
  pin : I
  time : ℕ
  wide : Prop
  entry : I → F

abbrev Table (F H I : Type) := H → Cell F I
def Cell.live (a : Cell F I) := 0 < a.time
def leader (M : Table F H I) (k : H) := R.ofAxis (M k).pin
def blank (k : H) : Cell F I := ⟨R.hub k,0,False,0⟩

def permits (M : Table F H I) (i : I) : Prop :=
  let k := R.ofAxis i
  (M k).live ∧ (if (M k).wide then i ≠ (M k).pin else i = R.hub k)

def Cell.fix (a : Cell F I) (i : I) : I → F :=
  axis F i - (a.entry i / a.entry a.pin) • axis F a.pin

def ray (M : Table F H I) (i : I) := (M (R.ofAxis i)).fix i

variable {R} (E : R.Resolution) (M : Table F H I)
structure Board : Prop where
  anchor : ∀ k, M (R.leader M k) = M k
  alone : ∀ k, ¬(M k).wide → R.leader M k = k
  touched : ∀ k, (M k).wide → (M k).live
  nonzero : ∀ k, (M k).live → (M k).entry (M k).pin ≠ 0
  narrow : ∀ k, (M k).live → ¬(M k).wide → (M k).entry (R.hub k) = 0
  before : ∀ k i, (M k).live → (¬(M (R.ofAxis i)).live ∨ (M k).time < (M (R.ofAxis i)).time) →
    (M k).entry i = 0
  equal : ∀ k l, (M k).time = (M l).time → (M k).entry = (M l).entry
  refines : ∀ k, E.together k (R.leader M k)
  bright : ∀ k, (M k).live → ¬E.dark k
  large : ∀ k, (M k).wide → E.full k
  first : ∀ k i, (M k).live → E.full k → E.row k i ≠ 0 →
    (M (R.ofAxis i)).live ∧ (M (R.ofAxis i)).time ≤ (M k).time ∧
      E.proportional k (M (R.ofAxis i)).entry

theorem empty_board : Board E R.blank := by
  have m (k) : R.leader R.blank k = k := R.own k
  refine ⟨fun k => congrArg R.blank (m k),fun k _ => m k,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact fun _ h => False.elim h
  · exact fun _ h => False.elim (Nat.lt_irrefl _ h)
  · exact fun _ h => False.elim (Nat.lt_irrefl _ h)
  · exact fun _ _ h => False.elim (Nat.lt_irrefl _ h)
  · exact fun _ _ _ => rfl
  · intro k; rw [m]; exact E.eqv.refl _
  · exact fun _ h => False.elim (Nat.lt_irrefl _ h)
  · exact fun _ h => False.elim h
  · exact fun _ _ h => False.elim (Nat.lt_irrefl _ h)

namespace Board
variable {E M} (b : Board E M) {i j : I} {k l : H}
include b
theorem same (p : M k = M l) : E.together k l := by
  have e : R.leader M k = R.leader M l := congrArg (fun z : Cell F I => R.ofAxis z.pin) p
  exact E.eqv.trans (b.refines k) (e.symm ▸ E.eqv.symm (b.refines l))

theorem eq (p : R.leader M k = R.leader M l) : M k = M l :=
  (b.anchor k).symm.trans ((congrArg M p).trans (b.anchor l))

theorem passive (k : H) : ¬R.permits M (M k).pin := by
  intro a
  have e : M (R.ofAxis (M k).pin) = M k := b.anchor k
  simp only [permits,e] at a
  by_cases u : (M k).wide
  · have h := a.2
    rw [ite_eq_left u] at h
    exact h rfl
  · have p := a.2
    rw [ite_eq_right u,show R.ofAxis (M k).pin = k from b.alone _ u] at p
    exact b.nonzero _ a.1 (by rw [p]; exact b.narrow _ a.1 u)

end Board
end NR53.Skew.Hubs
