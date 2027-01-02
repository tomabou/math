import NR15.Stairs.Birth
import NR15.Root.MdRevert
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Stairs


open NR53 NR15.Tenure
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n p k i j u v x y s t l r : ℕ}
  {c e : Mem ℕ}

open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Wedge.Spin.Deferred.Ledger NR53.Wedge.Spin.Deferred.Nested.Cycle
open NR53.Wedge.Recover NR53.Branched NR53.Branched.UpperFile
open NR15.Root NR15.Root.Cargo NR15.Flag.Lobby
variable [NeZero n] {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {h : Pitch} {g f z y₀ : Part F n} {φ ψ : Fin n ≃ Fin n}
  {a b d : Fin n → Fin n → Prop}
  {P : Parent F I n k a} {Q : Parent F I n k b} {R : Parent F I n k d}

open NR15.Root.Mid NR15.Root.Pivot NR53.Wedge.Spin.Deferred.Nested.Cut.Chime
variable {k₀ : ℕ} {O : Parent F J n k₀ a}
  {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
  {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold : Part F n}

variable {deck deck' : Deck F} {m₀ : Maps}

structure Bare (P : Parent F I n k a) : Prop where
  void : ∀ _ : I, False
  op : ∀ D, P.op D = LinearEquiv.refl _ _
  due : ∀ D, P.due D = 0

theorem initial (F : Type) [Field F] [DecidableEq F] (a : Fin n → Fin n → Prop) :
    Bare (NR15.Blank.floor F a) := by
  exact ⟨fun j => j.elim0,fun _ => NR15.Blank.op,
    fun D => by rw [Parent.due,Finset.univ_eq_empty,Finset.sum_empty,add_zero];rfl⟩

theorem Bare.shift (v₀ : Bare P) (g₀ : Cycle.Bound φ P Q) : Bare Q := by
  have t : Cycle.FixedOn P.base φ := fun j => (v₀.void j).elim
  refine ⟨v₀.void,fun D => (g₀.equal_op t D).trans (v₀.op D),?_⟩
  intro D
  rw [Parent.due,g₀.bill,show Finset.univ (α:=I) = ∅ by ext j; exact (v₀.void j).elim,Finset.sum_empty,add_zero]
  have e := v₀.due D
  rw [Parent.due,show Finset.univ (α:=I) = ∅ by ext j; exact (v₀.void j).elim,Finset.sum_empty,add_zero] at e
  exact e

abbrev Mapped (φ : Fin n ≃ Fin n) (m : Maps) := Cycle.Indices φ m.1 m.2
 
def LogSafe (h : Pitch) (u : ℕ) (D : J → Act F n) (j : ℕ) : Prop :=
  j ≤ h.H*h.H/4 + u ∧ ∀ i, (D i).touched.ncard ≤ u


/-- At each entry the lag is the time already spent by all newer entries.
The absolute start is unnecessary. The two maps are the conversion between
the current axes and those stored at the time of the split. -/
inductive Tower (h : Pitch) (deck : Deck F) (c E : Mem ℕ) :
    ∀ {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {a : Fin n → Fin n → Prop},
      ℕ → ℕ → Parent F I n k a → Part F n → Prop
  | empty {I : Type} [Fintype I] [DecidableEq I] {k : ℕ} {a : Fin n → Fin n → Prop}
      {P : Parent F I n k a} {g : Part F n} {u : ℕ} (v : Bare P) :
      Tower h deck c E (h.d+1) u P g
  | step {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
      {k k₀ i u t : ℕ} {a b : Fin n → Fin n → Prop}
      {P : Parent F I n k a} {Q : Parent F I n k b} {O : Parent F J n k₀ a}
      {base : I → ℕ} {stub : TagBase F} {active : Mem Bool} {flags : Mem ℕ}
      {book₀ : Binder F} {D₀ : J → Act F n} {m : ℕ} {old hot cold f : Part F n}
      {φ : Fin n ≃ Fin n}
      (made : Birth h i O old D₀ m book₀ P hot cold base stub active flags)
      (safe : LogSafe h (E (i+1)) D₀ m)
      (slot : (deck i).2 = box cold book₀ stub active flags)
      (pos : Mapped φ (deck i).1)
      (travel : Move h φ P hot Q f (h.height i) t)
      (clock : u+t ≤ h.time c i)
      (older : Tower h deck c E (i+1) (u+t) O old) :
      Tower h deck c E i u Q f


end NR15.Stairs
