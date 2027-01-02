import NR53.BookParts
import NR53.BookTypes

/-! Extend a local page to the ambient family by repeating its source outside the part. Only the restricted entries affect the test. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Recovery
open Finset Substitute Substitute.Pool NR53.Recovery.Labels
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {δ : ℝ}
open Force
namespace Book
variable {a : Argument F} {r : Panel.Reply} {P : Page F}
open Skew Skew.Hubs Wedge Wedge.Recover Groups Pins
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {b : Bool}
variable {d : Fan (Fin (size a)) (Fin (input a).count) (Fin (input a).h)}
  {f : Fin (input a).p × Bool → Fin (size a)}
  {ι : Fin (input a).p ⊕ Fin (input a).h → Fin (size a)}
variable {i j : Axis a}
open Heavy
open scoped Classical

def within (R : Hubs D H) (S : Set H) (i : Axis a) :=
  if i ∈ zone R S then i else source a

def lifted (R : Hubs D H) (S : Set H) :=
  (mtx a D (atN (size a) a.2)).submatrix (within R S) (within R S)

section
omit [DecidableEq F]
theorem contained (i : Axis a) : within R S i ∈ zone R S := by
  rw [within]
  split
  · assumption
  · trivial

theorem agreement :
    Scope.agrees R S (lifted R S) (mtx a D (atN (size a) a.2)) := by
  intro i x j y
  change i ∈ zone R S at x
  change j ∈ zone R S at y
  simp [lifted,within,x,y]

theorem lift_alt : Alt (lifted R S) :=
  (Force.build_alt D.form D.c (atN (size a) a.2)).pull _

namespace Parts
variable (l : Parts a R S d f ι)
include l

theorem listed (j : Fin (input a).count) :
    within R S (.inr (d.pos j)) = .inr (d.pos j) :=
  ite_eq_left (show (Sum.inr (d.pos j)) ∈ zone R S from (l.full _).mpr (.inl ⟨j,rfl⟩))

theorem paired (j : Fin (input a).p × Bool) :
    within R S (.inr (f j)) = .inr (f j) :=
  ite_eq_left (show (Sum.inr (f j)) ∈ zone R S from (l.full _).mpr (.inr ⟨j,rfl⟩))

end Parts
end
namespace Parts
variable (l : Parts a R S d f ι)
include l

theorem empty_block (i : ℕ) (u : i < (input a).a) (j : ℕ) (v : j < (input a).b) :
    (heavy a).data ((input a).c+i) ((input a).d+j) = 0 := by
  have := l.c
  have := l.r
  rw [same l.internal _ _ (by omega) (by omega) (by omega),l.void _ u _ v]

end Parts

end Book
end NR53.Recovery
