import FastLDMI.Numeric.Carry

/-!
# Composition of the scaling and numerical programs

Each call starts by building the entry state and ends by obtaining the
support mask from the physical store. Inside that pair of calls the digit
driver is fixed. All running times are linked by the execution relations.
Only the old solution and actual old store, not the proof matrix or the
sequence of previous stages, are passed to the routine for a new entry.
-/

open Finset LDMI LDMI.Check

namespace FastLDMI.Numeric.Dispatch

open Scaling

variable {K X Y : Type} {t m i : ℕ}

/-- Storage-dependent portions of the scaling interface. A separate
reader permits a compressed representation of the chosen pairs. -/
structure Entries (t m i : ℕ) (Y X : Type) where
  first : Task (Arg Y i) (Node t m X)
  carry : Task (Arg Y i × Answer i (Node t m X)) (Node t m X)
  read : Task (Node t m X) (Fin i → Bool)

namespace Entries

variable (C : Entries t m i Y X) (E : Engine t m (Fin i) K X)

def project : Code (fun z : Node t m X × (Fin i → Bool) => (z.2,z.1)) :=
  .pair (.atom .right) (.atom .left)

def run : Task (Node t m X) (Node t m X) :=
  fun x y k => ∃ a, E.Digit x y a ∧ k = a.total

def finish : Task (Node t m X) (Answer i (Node t m X)) :=
  Task.seq (run E) (Task.seq (Task.save C.read) project.run)

def program : Routines Y (Answer i (Node t m X)) i :=
  ⟨Task.seq C.first (C.finish E),Task.seq C.carry (C.finish E)⟩

def priceBound (entry read f α : ℕ) :=
  entry + (Engine.digitCost E.n E.data.M f α + (read + 2 + 4 + 1) + 1) + 1

structure Functional : Prop where
  first : Task.Deterministic C.first
  carry : Task.Deterministic C.carry
  read : Task.Deterministic C.read
  physical : Deterministic E.op

variable {C E}

theorem Functional.finish (h : C.Functional E) : Task.Deterministic (C.finish E) := by
  have r : Task.Deterministic (run E) := by
    rintro x y z k l ⟨a,p,rfl⟩ ⟨b,q,rfl⟩
    obtain ⟨rfl,rfl⟩ := p.unique h.physical q
    exact ⟨rfl,rfl⟩
  apply r.seq
  apply Task.Deterministic.seq
  · apply Task.Deterministic.save
    exact h.read
  rintro x y z k l ⟨rfl,rfl⟩ ⟨rfl,rfl⟩
  exact ⟨rfl,rfl⟩

theorem Functional.deterministic (h : C.Functional E) : (C.program E).Deterministic := by
  constructor
  · apply Task.Deterministic.seq
    · exact h.first
    exact h.finish
  · apply Task.Deterministic.seq
    · exact h.carry
    exact h.finish

variable [Field K]

/-- These certificates refer to the fresh matrix of a single digit. -/
def Stored (E : Engine t m (Fin i) K X) (F : Finset (Fin i) → Prop)
    (b : Fin i → ℤ) (s : Answer i (Node t m X)) :=
  support s.1 = (E.face s.2).origin ∧
  ∃ A, Complete A = F ∧ E.FinishedDigit A b s.2

variable {F : Finset (Fin i) → Prop} {y : Y} {entry read u f α : ℕ}
    {b c : Fin i → ℤ} {s : Answer i (Node t m X)} {A : Mat (Axes (Fin t) (Fin i)) K}
    {x : Node t m X}

theorem Stored.optimum (h : Stored E F b s) :
    ∃ z, (∀ j, BoundedMark (quota E.n) (z j)) ∧ Minimum F (marked b z) (support s.1) := by
  obtain ⟨eq,A,same,endState⟩ := h
  rw [eq,← same]
  exact ⟨_,endState.marks,endState.minimum⟩

/-- The only inter-digit expenditures are building the next input and
obtaining a mask. In particular there is no budget or progress premise
about the shape or number of rounds inside any digit. -/
structure Laws (C : Entries t m i Y X) (E : Engine t m (Fin i) K X)
    (y : Y) (F : Finset (Fin i) → Prop) (entry read u α : ℕ) : Prop where
  first : ∀ b, (∀ j, b j = -1 ∨ b j = 0) →
    ∃ A x, Task.Under C.first (incoming y (Driver.reset E.n) b) x entry ∧
      E.Prepared F A b x u α ∧ Engine.firstFloor E.n ≤ (E.snap x).potential b
  carry : ∀ b c s, Stored E F b s → Follows b c →
    ∃ A x, Task.Under C.carry (incoming y (Driver.reset E.n) c,s) x entry ∧
      E.Prepared F A c x u α ∧ E.previous b s.2 ≤ (E.snap x).potential c
  reader : ∀ {b A x}, Complete A = F → E.FinishedDigit A b x →
    ∃ bits, Task.Under C.read x bits read ∧ support bits = (E.face x).origin

theorem Laws.finish (h : C.Laws E y F entry read u α)
    (rate : Rate E.data.M E.Q u f) (p : E.Prepared F A b x u α)
    (cmp : E.Comparator A b x) :
    ∃ s, Stored E F b s ∧ Task.Under (C.finish E) x s
      (Engine.digitCost E.n E.data.M f α + (read + 2 + 4 + 1) + 1) := by
  obtain ⟨pay⟩ := p.payment
  obtain ⟨v,a,go,done,cost⟩ := p.system.solve p.good p.reset rate cmp pay
  obtain ⟨mask,r,e⟩ := h.reader p.same done
  have runCost : Task.Under (run E) x v (Engine.digitCost E.n E.data.M f α) :=
    ⟨a.total,⟨a,(go v a).mpr ⟨rfl,rfl⟩,rfl⟩,cost⟩
  exact ⟨(mask,v),⟨e,A,p.same,done⟩,runCost.seq (r.save.seq (project.done (v,mask)))⟩

theorem Laws.digits (h : C.Laws E y F entry read u α)
    (rate : Rate E.data.M E.Q u f) :
    DigitLaw (C.program E) y (Driver.reset E.n) (Stored E F)
      (priceBound E entry read f α) := by
  constructor
  · intro b sgn
    obtain ⟨A,x,r,p,lo⟩ := h.first b sgn
    obtain ⟨s,out,k⟩ := h.finish rate p (p.initial sgn lo)
    exact ⟨s,out,r.seq k⟩
  · intro b c s old step
    obtain ⟨A,x,r,p,lo⟩ := h.carry b c s old step
    obtain ⟨_,B,same,done⟩ := old
    obtain ⟨z,out,k⟩ := h.finish rate p (p.refine done same step lo)
    exact ⟨z,out,r.seq k⟩

theorem Laws.dimensions (h : C.Laws E y F entry read u α) :
    0 < E.n ∧ i ≤ E.n := by
  obtain ⟨_,_,_,p,_⟩ := h.first (fun _ => 0) (fun _ => Or.inr rfl)
  exact ⟨p.system.positive,p.pairs⟩

theorem Laws.optimize (h : C.Laws E y F entry read u α) (det : C.Functional E)
    (rate : Rate E.data.M E.Q u f) {W : ℕ} (c : Fin i → ℤ)
    (hc : ∀ j, (c j).natAbs ≤ sourceBound E.n W) :
    ∃ v k, (∀ w l, Driver.optimize (C.program E) (y,E.n,c) w l ↔ w = v ∧ l = k) ∧
      Minimum F c (support v) ∧
      k ≤ (horizon E.n W + 1) * (priceBound E entry read f α + 1024*E.n) + 2 :=
  Driver.optimize_spec det.deterministic (h.digits rate) (fun _ _ => Stored.optimum)
    h.dimensions.1 h.dimensions.2 c hc

end Entries
end FastLDMI.Numeric.Dispatch
