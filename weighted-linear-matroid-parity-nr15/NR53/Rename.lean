import NR53.Strict

/-! Real pair IDs are unchanged. The tail of the coordinate order
and the tail of the pair order use the same enumeration of private IDs. -/
set_option autoImplicit false
noncomputable section
namespace NR53
open Finset Matrix CrossInverse
variable {F : Type} [Field F] {r p h k a b c d e : ℕ}

def glue (f : Fin a → Fin b) (g : Fin c → Fin d) : Fin (a+c) → Fin (b+d) :=
  Fin.addCases (fun i => Fin.castAdd d (f i)) (fun j => Fin.natAdd b (g j))

@[simp] theorem glue_left (f : Fin a → Fin b) (g : Fin c → Fin d) (i : Fin a) :
    glue f g (Fin.castAdd c i) = Fin.castAdd d (f i) := by simp [glue]

@[simp] theorem glue_right (f : Fin a → Fin b) (g : Fin c → Fin d) (i : Fin c) :
    glue f g (Fin.natAdd a i) = Fin.natAdd b (g i) := by simp [glue]

theorem glue_inj {f : Fin a → Fin b} {g : Fin c → Fin d}
    (h : Function.Injective f) (j : Function.Injective g) :
    Function.Injective (glue f g) := by
  intro x y eq
  induction x using Fin.addCases <;> induction y using Fin.addCases <;>
    simp only [glue_left,glue_right,Fin.ext_iff,Fin.val_castAdd,Fin.val_natAdd] at eq ⊢
  · rw [h (Fin.ext eq)]
  · omega
  · omega
  · rw [j (Fin.ext (Nat.add_left_cancel eq))]

theorem Labels.join {T : Selection (b+d)} {f : Fin a → Fin b} {g : Fin c → Fin d}
    (x : Labels (Extra.front b d T) f) (y : Labels (Extra.back b d T) g) :
    Labels T (glue f g) := by
  refine ⟨glue_inj x.inj y.inj,fun i => ⟨?_,?_⟩⟩
  · intro hi
    induction i using Fin.addCases with
    | left i =>
      obtain ⟨l,rfl⟩ := (x.range _).mp ((Extra.front_iff _ _).mpr hi)
      exact ⟨Fin.castAdd c l,glue_left _ _ _⟩
    | right j =>
      obtain ⟨l,rfl⟩ := (y.range _).mp ((Extra.back_iff _ _).mpr hi)
      exact ⟨Fin.natAdd a l,glue_right _ _ _⟩
  · rintro ⟨l,rfl⟩
    induction l using Fin.addCases with
    | left i =>
      rw [glue_left]
      exact (Extra.front_iff _ _).mp (x.member i)
    | right j =>
      rw [glue_right]
      exact (Extra.back_iff _ _).mp (y.member j)

structure Renaming (B : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F)
    (f : Fin (r+k) → Fin (r+h)) (g : Fin k → Fin h) : Prop where
  front : Labels (Extra.front (r+h) h (retained B)) f
  tail : Labels (Extra.back (r+h) h (retained B)) g

namespace CrossInverse
variable {B K : Matrix (Fin (r+h+h)) (Fin (r+h+h)) F} {D : Prices (r+h+h) e}

theorem back_retained (b : CrossInverse (D.face K) B) (a : D.located K)
    (p : Bipartite K (tailSet (r+h) h)) (j : Fin h) :
    j ∈ Extra.back (r+h) h (retained B) ↔ Fin.natAdd (r+h) j ∉ used B := by
  have z : Fin.natAdd (r+h) j ∉ used Bᵀ :=
    fun t => disjoint_left.mp (b.sides a p).2 t (tail_mem _ _)
  simp [Extra.back_iff,retained,omitted,z]

theorem sizes (b : CrossInverse (D.face K) B) (a : D.located K)
    (p : Bipartite K (tailSet (r+h) h)) :
    (Extra.back (r+h) h (retained B)).card + (used B).card = h ∧
    (Extra.front (r+h) h (retained B)).card = r+(Extra.back (r+h) h (retained B)).card := by
  let U := Extra.back (r+h) h (retained B)
  have eq : Extra.encode (∅ : Selection (r+h)) U = tailSet (r+h) h \ used B := by
    ext i
    induction i using Fin.addCases with
    | left j => simp
    | right j => simp [U,b.back_retained a p]
  have t := card_sdiff_add_card_eq_card (b.sides a p).1
  rw [← eq,Extra.count,card_empty,zero_add,tail_card] at t
  have z := b.lost a p
  have u := Extra.count (Extra.front (r+h) h (retained B)) U
  unfold U at *
  rw [Extra.recover] at u
  omega

end CrossInverse
end NR53
