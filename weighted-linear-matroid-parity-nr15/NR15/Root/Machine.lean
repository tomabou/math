import NR15.Root.Transport
import NR15.Root.Alternate
import NR15.Root.Blank
import NR15.Root.Units

/-! Correctness of an arbitrary sequence of successful residual
two-singleton tests. Maximality is tested only among strict raises
above the present choice. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Board
open NR53 NR53.Branched NR53.Skew NR53.Wedge Finset Matrix Tags Schur
variable {F J : Type} [Field F] [Fintype J] [DecidableEq J]
  {Y : J → Type} [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
  {a b c o : ∀ i, Y i} {rank : ∀ i, Y i → ℕ}
  {n r l : ℕ} {S T U : Selection r} {Z : Finset (Fin n)}
  {M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F}
  {z : Depot F} {m : Fin n → Fin n} {g : ↥S → Fin n}
  {f : Fin n → Prop} {d : Mem ℕ}
  {V : Type} [AddCommGroup V] [Module F V]
  {u : ∀ i,Y i → V} {test : Selection r → (J → V) → F}

def Models (M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F)
    (m : Fin n → Fin n) (g : ↥S → Fin n) (o : ∀ i, Y i)
    (u : ∀ i,Y i → V) (test : Selection r → (J → V) → F) :=
  ∀ T, T ⊆ S → ∀ a,
    test T (Slots.evaluate u a) ≠ 0 ↔ Nonsingular (augmented M) (used o a (axes m g T))

def Accepted (M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F)
    (o a b : ∀ i, Y i) (A Z : Finset (Fin n)) :=
  Nonsingular (remaining M o a A) (next o a b Z)

structure Success (M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F)
    (rank : ∀ i, Y i → ℕ) (o a b : ∀ i, Y i) (A Z : Finset (Fin n)) : Prop where
  rise : Slots.Weak rank a b
  found : Accepted M o a b A Z
  greatest : ∀ c, Slots.Weak rank a c → Slots.Weak rank b c → Accepted M o a c A Z → c = b

def Halted (M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F)
    (rank : ∀ i, Y i → ℕ) (o a : ∀ i,Y i) (A W : Finset (Fin n)) :=
  ∀ Z ⊆ W, Z.card = 2 → ∀ b, Slots.Weak rank a b → ¬Accepted M o a b A Z

inductive Machine (M : Matrix (Plain (Fin n) Y) (Plain (Fin n) Y) F)
    (m : Fin n → Fin n) (g : ↥S → Fin n) (rank : ∀ i, Y i → ℕ) (o : ∀ i, Y i) :
    Selection r → (∀ i,Y i) → ℕ → Prop
  | start : Machine M m g rank o S o 0
  | step {T : Selection r} {a b : ∀ i,Y i} {l : ℕ} {Z : Finset (Fin n)}
      (prev : Machine M m g rank o T a l)
      (available : Z ⊆ Units.pending m g T) (two : Z.card = 2)
      (hit : Success M rank o a b (axes m g T) Z)
      {U : Selection r} (kept : U ⊆ T) (spent : Units.more m g T U = Z) :
      Machine M m g rank o U b (l+1)

theorem Machine.next (prev : Machine M m g rank o T a l)
    (available : Z ⊆ Units.pending m g T) (two : Z.card = 2)
    (hit : Success M rank o a b (axes m g T) Z) :
    ∃ U, Machine M m g rank o U b (l+1) := by
  obtain ⟨U,s,e⟩ := Units.choose available
  exact ⟨U,prev.step available two hit s e⟩

section
variable (v : Models M m g o u test) (h : Slots.First rank o)
include v h

theorem Models.advance (st : T ⊆ S) (tu : U ⊆ T)
    (old : test T (Slots.evaluate u a) ≠ 0) (rise : Slots.Weak rank a b) :
    Accepted M o a b (axes m g T) (Units.more m g T U) ↔
      test U (Slots.evaluate u b) ≠ 0 := by
  rw [v _ (tu.trans st),Accepted,Board.advance (h.keep rise)
    (Units.away ..) ((v _ st _).mp old),Units.join _ _ tu]

variable (pins : Pins f m g d) (initial : Slots.Maximal (test S) u rank o)
include pins initial

theorem Machine.steps (p : Machine M m g rank o T a l) :
    Slots.Steps test u rank S T a l := by
  induction p with
  | start => exact .start initial
  | @step T a b l Z prev av two hit U tu spent ih =>
    obtain ⟨st,_,old⟩ := ih.progress
    subst Z
    exact .next ih tu ((Units.gain pins st tu).symm.trans two) hit.rise
      ((v.advance h st tu old.valid hit.rise).mp hit.found)
      (fun c ac bc e => hit.greatest c ac bc ((v.advance h st tu old.valid ac).mpr e))

theorem Machine.failed (p : Machine M m g rank o T a l)
    (z : Halted M rank o a (axes m g T) (Units.pending m g T)) :
    Slots.Failed test u rank T a := by
  obtain ⟨st,_,old⟩ := (p.steps v h pins initial).progress
  intro U tu two b rise
  exact Classical.byContradiction fun e =>
    z _ (Units.available ..) ((Units.gain pins st tu).trans two) b rise
      ((v.advance h st tu old.valid rise).mpr e)

end
end NR15.Root.Board
