import NR53.FileTreeRecords

/-! A single step preserves the induced order of all old handles and realizes exactly the chosen insertion boundary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree
open Finset
variable {S T U V : Finset ℕ} {a b c f g h i j k m n r s t u v w x y z H : ℕ}
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
open PriorityTree
variable {B : Board} {A : Mem ℕ} {T₀ : I → ℝ}
  {e₀ : I → X} {h₀ i₀ a₀ j₀ r₀ : X → ℕ} {B₀ : X → Board}
open Phys.Uncut.Timeline.Track (pointAt point_mem point_present point_strict point_image)
variable {P : Plan} {p₀ : X → Plan}
variable {M C : Board} {v₀ : X → Bool} {bit : Bool}
variable {f₁ : X → Mem ℕ} {p₁ : I → Plan} {M₁ : I → Board} {b₁ : I → Bool}
  {u₁ j₁ : I → ℕ} {Q₁ R₁ : I → Mem ℕ}
variable {D E W : Finset ℕ}

variable {C₀ : File} (s₀ : Stored H D S C₀) (p : P.Valid H S a h) (l : u ∉ D)
include s₀ p l

theorem Stored.relocate (r : i ∈ D) :
    (record P C₀ u).2.1 i = move S a h (C₀.2.1 i) :=
  patch_old p s₀.links l r

theorem Stored.introduce : (record P C₀ u).2.1 u = fresh S a h :=
  (pair_end p s₀.links l).1

theorem Stored.compare (r : i ∈ D) (t : j ∈ D) :
    (record P C₀ u).2.1 i < (record P C₀ u).2.1 j ↔ C₀.2.1 i < C₀.2.1 j := by
  rw [s₀.relocate p l r,s₀.relocate p l t]
  exact (move_mono p.room).lt_iff_lt (s₀.links.forward _ r).1 (s₀.links.forward _ t).1

theorem Stored.boundary (r : i ∈ D) :
    (record P C₀ u).2.1 i < (record P C₀ u).2.1 u ↔ C₀.2.1 i < a := by
  rw [s₀.relocate p l r,s₀.introduce p l]
  exact move_before p.room (s₀.links.forward _ r).1

theorem Stored.carry (v : E ⊆ D) (m : Keeps H C₀ E M) (bit : Bool) :
    Keeps H (record P C₀ u) (if bit then insert u E else E) (transport P M bit) := by
  have y : E.image C₀.2.1 ⊆ S := by
    intro b e
    obtain ⟨x,t,rfl⟩ := mem_image.mp e
    exact (s₀.links.forward _ (v t)).1
  have z : E.image (record P C₀ u).2.1 = (E.image C₀.2.1).image (move S a h) := by
    rw [image_image]
    exact image_congr fun _ e => s₀.relocate p l (v e)
  unfold Keeps
  have q := p.mask m y bit
  cases bit
  · rw [ite_eq_right (by decide),z];exact q
  rw [ite_eq_left rfl,image_insert,z,s₀.introduce p l]
  exact q

end NR53.OrderTree
