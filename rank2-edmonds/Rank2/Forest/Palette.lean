import Rank2.Forest.Pairs
import Rank2.Forest.Directions

/-!
# Entries usable by forest predicates

The arbitrary right index permits a finite number of extra columns,
for example Rv and the probe at the start of the epoch. Frozen entries
in a comparison are independent of a displacement.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit
open Internal Bundle Transfer Pencil
open scoped Matrix

inductive Key (m : ℕ) (J T : Type)
  | core (p q : Line m)
  | terminal (p : Line m) (j : J)
  | frozen (t : T)

structure Palette (m : ℕ) (J T K : Type) where
  C : Mid m K
  R : Matrix (Line m) J K
  fixed : T → K

namespace Palette

variable {m s : ℕ} {J T K : Type} [Field K] (P : Palette m J T K)

def read : Key m J T → K
  | .core p q => P.C p q
  | .terminal p j => P.R p j
  | .frozen t => P.fixed t

def moved (S : Mid m K) : Palette m J T K :=
  ⟨advance P.C S,moveR P.C S P.R,P.fixed⟩

def west (σ : Fin s → Fin m) (a : Key m J T) (p : Line s) : K :=
  match a with
  | .core i _ | .terminal i _ => P.C i (atLine σ p)
  | .frozen _ => 0

def north (σ : Fin s → Fin m) (p : Line s) (a : Key m J T) : K :=
  match a with
  | .core _ j => P.C (atLine σ p) j
  | .terminal _ j => P.R (atLine σ p) j
  | .frozen _ => 0

def openAt (x : Fin m → K) (σ : Fin s → Fin m) : Family (Key m J T) s K :=
  ⟨x ∘ σ,subB σ P.C,P.read,Matrix.of (P.west σ),Matrix.of (P.north σ)⟩

def insert (σ : Fin s → Fin m) (S : Mid s K) := pick σ * S * (pick σ)ᵀ

theorem inserted_product {I U : Type} (σ : Fin s → Fin m) (S : Mid s K)
    (L : Matrix I (Line m) K) (R : Matrix (Line m) U K) :
    L * insert σ S * R = L.submatrix id (atLine σ) * S * R.submatrix (atLine σ) id := by
  rw [insert,← mul_pick,← pick_mul]
  simp only [Matrix.mul_assoc]

theorem moved_read (x : Fin m → K) (σ : Fin s → Fin m) (S : Mid s K) :
    (P.openAt x σ).moved S = (P.moved (insert σ S)).read := by
  funext a
  cases a
  · rw [moved,read,advance,inserted_product]
    simp [openAt,Family.moved,read,Matrix.mul_apply,west,north]
  · rw [moved,read,moveR,inserted_product]
    simp [openAt,Family.moved,read,Matrix.mul_apply,west,north]
  · simp [openAt,Family.moved,read,moved,Matrix.mul_apply,west,north]

def patch (x : Fin m → K) (σ : Fin s → Fin m) (y : Fin s → K) :=
  x + Bundle.extend σ (y-x ∘ σ)

theorem insert_resolves (C : Mid m K) (σ : Fin s → Fin m) {u : Fin s → K} {S : Mid s K}
    (h : Resolves (subB σ C) (scales u) S) :
    Resolves C (scales (Bundle.extend σ u)) (insert σ S) := by
  rw [← pick_sub] at h
  rw [scale_extend]
  exact restrict_res _ h

theorem holds {x : Fin m → K} {σ : Fin s → Fin m} {l : List (Test (Key m J T))}
    {y : Fin s → K} (h : (P.openAt x σ).Holds l y) :
    ∃ S, Resolves P.C (scales (patch x σ y - x)) S ∧ Clear (P.moved S).read l := by
  obtain ⟨S,hs,he⟩ := h
  rw [moved_read] at he
  rw [patch,add_sub_cancel_left]
  exact ⟨_,insert_resolves _ _ hs,he⟩

end Palette
end Rank2.Forest.Circuit
