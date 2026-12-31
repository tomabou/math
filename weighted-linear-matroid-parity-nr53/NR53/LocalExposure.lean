import NR53.GatherWedge
import NR53.ReleaseAxes

/-! Local expressions can be repriced by changing only the prices
outside their support. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I H G : Type} [Field F]
  [DecidableEq I] {p q s : I → ℤ} {P : H → FamilyOut F I} {S T : Set I} {w b u d : ℤ}
  {x y z t : Ext F (I → F)}

namespace OnAxes
theorem more (a : OnAxes S x) (h : S ⊆ T) : OnAxes T x := by
  induction a with
  | unit => exact .unit
  | zero => exact .zero
  | add _ _ i j => exact i.add j
  | scale c _ i => exact i.scale c
  | left e _ i => exact .left (h e) i

theorem image_eq (h : OnAxes S x) {f g : (I → F) →ₗ[F] (I → F)}
    (e : ∀ i ∈ S, f (axis F i) = g (axis F i)) : push f x = push g x := by
  induction h with
  | unit => simp
  | zero => simp
  | add _ _ i j => rw [map_add,map_add,i,j]
  | scale c _ i => rw [map_smul,map_smul,i]
  | @left _ i h _ ih => simp only [basisElt,map_mul,push_gen,e i h,ih]

theorem fixed (h : OnAxes S x) {f : (I → F) →ₗ[F] (I → F)}
    (e : ∀ i ∈ S, f (axis F i) = axis F i) : push f x = x := by
  induction h with
  | unit => simp
  | zero => simp
  | add _ _ i j => rw [map_add,i,j]
  | scale c _ i => rw [map_smul,i]
  | @left _ i h _ ih => simp only [basisElt,map_mul,push_gen,e i h,ih]

theorem in_span {V : Set (Ext F (I → F))} (h : x ∈ Submodule.span F V)
    (a : ∀ y ∈ V, OnAxes S y) : OnAxes S x := by
  induction h using Submodule.span_induction with
  | mem y u => exact a y u
  | zero => exact .zero
  | add _ _ _ _ i j => exact i.add j
  | smul r _ _ i => exact i.scale r

end OnAxes

theorem Exposure.localize (h : Exposure p s w b x y) (a : OnAxes S x) (d : OnAxes S y)
    (e : ∀ i ∈ S, p i = q i) : Exposure q s w b x y := by
  classical
  have u := h.transport (q := q) (r := s) (f := mask F S) (g := mask F S)
    (fun i => by
      rw [mask_axis]
      split
      next r => rw [e i r]; exact Exposure.atom _ _ _
      · rw [map_zero]; exact .zero)
  rwa [a.masked,d.masked] at u

def Located (P : FamilyOut F I) (S : Set I) :=
  ∀ {w b x y}, P w b x y → OnAxes S x

theorem Join.place {A : Set H} (m : Join P A w b x y)
    (h : ∀ i ∈ A, Located (P i) S) : OnAxes S x := by
  induction m with
  | empty => exact .unit
  | take u q _ v => exact (h _ u q).product (v (fun i l => h i l.1))

end NR53.Wedge
