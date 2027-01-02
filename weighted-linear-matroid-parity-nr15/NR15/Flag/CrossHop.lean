import NR15.Flag.CrossArm
import NR15.Flag.CrossPale
/-! A step with its local immutable conditions, before choosing
an interval of execution. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Crossing
open NR53 NR15.Run NR15.Flag.Numerical Finset
open NR15.Flag.Aux.Pulse NR15.Flag.Dyad
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {i j k l n m o p t : ℕ} {back c : Bool} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}

variable {d : Mem (Event F)} {S U : Set ℕ} {P Q R : Claim F}
    {G H M : Mem F}


open Ordered Ordered.Bundle

variable {X Y : Bundle.Packet} {a b : Mem F}


def Hop (d : Mem (Event F)) (o l : ℕ) (back c : Bool)
    (X Y : Bundle.Packet) (a b : Mem F) (S : Set ℕ) (R : Claim F) :=
  support X c ∩ support Y c ⊆ S ∧ S ⊆ support Y c ∧
  Pass d o 1 c l back S
    (carries (support X c) (support Y c) S a b R)
    (stores (support X c) (support Y c) a b R)

theorem heavy_hop (h :
    Pass d o 1 c l back (support Y c)
      (fun G => sees (support X c) a G ∧ R G)
      (stores (support X c) (support Y c) a b R)) :
    Hop d o l back c X Y a b (support Y c) R := by
  refine ⟨Set.inter_subset_right,Set.Subset.refl _,?_⟩
  have e : carries (support X c) (support Y c) (support Y c) a b R =
      (fun G => sees (support X c) a G ∧ R G) := by
    funext G
    simp [carries,sees]
  rwa [e]

theorem pale_hop (f : support X c ⊆ support Y c)
    (h : Pass d o 1 c l back (support X c)
      (carries (support X c) (support Y c) (support X c) a b R)
      (stores (support X c) (support Y c) a b R)) :
    Hop d o l back c X Y a b (support X c) R :=
  ⟨Set.inter_subset_left,f,h⟩

theorem Hop.localize {A : Mem Bundle.Packet} {D : Grid F} {S : ℕ → Set ℕ} {E : ℕ → Claim F}
    (h : Hop d o l back c (A o) (A (o+1)) (D o) (D (o+1)) (S o) (E o)) :
    Weave.Local d A c D S E l back o :=
  ⟨h.1,h.2.1,h.2.2⟩

end NR15.Flag.Aux.Crossing
