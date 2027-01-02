import NR53.GateRelay
import NR53.PortSpec
import NR53.Fan

/-! The two terminal rows of the test are genuine fixed coordinates of a principal submatrix. Duplicated ports imply failure. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Force
open Matrix Finset Skew Skew.Fan
variable {F I A H P : Type} [Field F]
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F} {ρ : Bool → Bool}
  {Q : Set Bool} {X : Set I}
open Hubs
variable {U V G : Type} [Fintype I] [DecidableEq I]
  {D : Family F I U} {R : Hubs D G} {z : I → F} {T : Finset U}

def addr : Bool ⊕ I → Option (Option I)
  | .inl false => some none
  | .inl true => none
  | .inr i => some (some i)

def push (f : V → I) : Option (Option V) → Bool ⊕ I
  | none => .inl true
  | some none => .inl false
  | some (some i) => .inr (f i)

def build (A : Matrix I I F) (c z : I → F) :=
  (border (border A c) (cons 0 z)).submatrix addr addr

omit [DecidableEq I] in
theorem build_alt {A : Matrix I I F} (a : Alt A) (c z : I → F) :
    Alt (build A c z) :=
  ((a.border c).border (cons 0 z)).pull _

omit [Fintype I] [DecidableEq I] in
theorem range_push (f : V → I) : Set.range (push f) = actual (Set.range f) := by
  ext x
  constructor
  · rintro ⟨(_|_|i),rfl⟩
    · trivial
    · trivial
    · exact ⟨i,rfl⟩
  · rcases x with (_|_)|x
    · exact fun _ => ⟨some none,rfl⟩
    · exact fun _ => ⟨none,rfl⟩
    · rintro ⟨i,rfl⟩; exact ⟨some (some i),rfl⟩

omit [Fintype I] [DecidableEq I] in
theorem inj_push (f : V → I) : Function.Injective (push f) ↔ Function.Injective f := by
  constructor
  · intro h i j e
    exact Option.some.inj (Option.some.inj
      (h (a₁:=some (some i)) (a₂:=some (some j)) (congrArg Sum.inr e)))
  · intro h
    rintro (_|_|i) (_|_|j) e <;> simp [push,h.eq_iff] at e ⊢
    exact e

theorem criterion {A : Matrix I I F} {c : I → F} [Fintype V] (f : V → I) :
    Test (A.submatrix f f) (c ∘ f) (z ∘ f) 0 ↔
      Function.Injective f ∧ NonsingularOn (build A c z) (actual (Set.range f)) := by
  have e : (build A c z).submatrix (push f) (push f) =
      border (border (A.submatrix f f) (c ∘ f)) (cons 0 (z ∘ f)) := by
    ext (_|_|i) (_|_|j) <;> rfl
  rw [Test,← e,range_regular,range_push,inj_push]

theorem success :
    R.success z T ↔ Function.Injective (R.port T) ∧
      NonsingularOn (build D.B D.c z) (actual (Set.range (R.port T))) :=
  criterion _

end NR53.Force
