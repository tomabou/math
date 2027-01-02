import NR53.FieldBook

/-! Before adding any wires, the physical table consists of
the ordinary axes at the same site with no internal contacts.
The map M describes the resulting action on external matrices. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Phys
open Finset Matrix Skew Classical
variable {F I V E : Type} [Field F] [Fintype I] [Fintype V] [Fintype E]
  [DecidableEq I] [DecidableEq V] {A B C : Matrix I I F} {c : I → F}
  {j : I} {p s : I → ℤ} {a : I → I} {G : Set I} {d : ℕ}

variable {L : Set V} {D : Cuts E V} {i k : I}
  {w : I → ℤ} {root : I → I} {u t : ℤ} {m : V → F}

variable {b : I → I} {M : Matrix I I F → Matrix I I F}
structure Board (F I E V : Type) extends FieldBook F I E V where
  port : I ↪ V
  anchor : V → I

variable {T : Board F I E V}

namespace Board

structure Valid (T : Board F I E V) (s w : I → ℤ) (root a : I → I) (p : I → ℤ)
    (M : Matrix I I F → Matrix I I F) : Prop where
  fits : T.toFieldBook.Fits s w root
  original : ∀ i, T.anchor (T.names.first i) = i
  center : ∀ i, T.anchor (T.port i) = i
  pair : ∀ e, T.anchor (T.names.extra e false) = T.anchor (T.names.extra e true)
  cover : ∀ i k, root i = root k → a i = a k
  held : ∀ e, ∀ x ∈ T.cuts.part e, ∀ y ∈ T.cuts.part e, a (T.anchor x) = a (T.anchor y)
  inside : ∀ x y, T.mat x y ≠ 0 → a (T.anchor x) = a (T.anchor y)
  sign : ∀ i, T.side (T.port i) = s i
  price : ∀ i, T.fee (T.port i) = p i + T.cuts.depth (T.port i)
  parity : ∀ x, (T.fee x - T.cuts.depth x) % 2 = p (T.anchor x) % 2
  models : ∀ B : Matrix I I F, Alt B → ∀ S : Set I,
    NonsingularOn (T.mat + plug T.port B) (T.names.keep S) ↔ NonsingularOn (M B) S

def initial (F : Type) [Field F] (s w : I → ℤ) : Board F I Empty I where
  names :=
    { toFun := Sum.elim id (fun z => z.1.elim)
      invFun := Sum.inl
      left_inv := by rintro (x|⟨e,b⟩); rfl; exact e.elim
      right_inv := fun _ => rfl }
  side := s
  fee := w
  cuts := ⟨Empty.elim,Empty.elim⟩
  mat := 0
  port := Function.Embedding.refl I
  anchor := id

theorem initial_valid (s w : I → ℤ) (root : I → I) :
    (initial F s w).Valid s w root root w id := by
  refine ⟨?_,fun _ => rfl,fun _ => rfl,fun e => e.elim,fun _ _ h => h,
    fun e => e.elim,fun _ _ h => (h rfl).elim,fun _ => rfl,?_,?_,?_⟩
  · exact ⟨fun _ => rfl,fun _ => rfl,fun _ _ _ e => e.elim,fun e => e.elim,
      fun e => e.elim,fun e => e.elim,fun e => e.elim,fun e => e.elim,Alt.zero,
      fun _ _ h => (h rfl).elim⟩
  · intro i; simp [Cuts.depth,initial]
  · intro x; simp [Cuts.depth,initial]
  · intro B _ S
    have e : plug (Function.Embedding.refl I) B = B := by
      ext i k
      exact plug_at (f := Function.Embedding.refl I) i k
    have f : (initial F s w).names.keep S = S := by
      ext i
      exact (initial F s w).names.keep_first S i
    rw [f]
    change NonsingularOn (0 + plug (Function.Embedding.refl I) B) S ↔ NonsingularOn B S
    rw [zero_add,e]

end Board
end NR53.Phys
