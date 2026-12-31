import Rank2.Internal.PulseIdentity

/-! Change the center of a triangle without a gauge normalization. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Pulse
open Cut (src snk line column Row Col)
open Rank2.Prime (P Q H R Edge Far gap Standard clean feedback Silent Locked)
open Transfer Pencil Bridge
open scoped Matrix
variable {m : ℕ} {K : Type} [Field K] {W Z : Cells m K} {i j k l : Fin m}
    {s u x y : K} {F G F' G' : Frames m K} {f : Fin m → Row K}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {M D E T : Mat2 K}
open Rank2.Prime (Full Half Balanced Positive Ray Ext inc ind point AM At Taylor)
variable {L : Type} [Field L] {D : Cells m L} {g : K →+* L}
variable {r : Fin m → K} {v : K}

theorem determinant (W : Cells m K) (i j) :
    (W i j).det = P W i j * R W i j - Q W i j * H W i j := by
  rw [Matrix.det_fin_two]; rfl

theorem linear_rev (h : Standard W) (e : Edge W i j) (f : Edge W i k) (g : Edge W j k) :
    linear W j i k = -linear W i j k := by
  rw [linear,linear,h.swap i j,h.reverse e,h.reverse (h.back e),h.reverse f,h.reverse g]
  ring

theorem quad_rev (h : Standard W) (e : Edge W i j) (f : Edge W i k) (g : Edge W j k) :
    quad W j i k = -quad W i j k := by
  simp only [quad,Rank2.Prime.path_eq,h.reverse e,h.reverse (h.back e),
    h.reverse (h.back f),h.reverse (h.back g),h.swap i j,h.swap i k,h.swap j k,
    h.opposite e]
  ring

theorem Id.reverse (hh : Id W i j k l) (h : Standard W) (e : Edge W i j)
    (f : Edge W i k) (g : Edge W j k) : Id W j i k l := by
  constructor
  · rw [linear_rev h e f g,hh.fst,h.swap i j,neg_mul]
  · rw [quad_rev h e f g,hh.snd,h.swap i j,neg_mul]

def correction (W : Cells m K) (i j k : Fin m) := H W i k * P W i j - H W i j * P W i k

theorem linear_swap (h : Standard W) (e : Edge W i j) (f : Edge W i k) :
    linear W i k j = linear W i j k + 2 * correction W i j k := by
  rw [linear,linear,h.swap j k,h.reverse e,h.reverse f,correction]
  ring

theorem quad_swap (h : Standard W) (e : Edge W i j) (f : Edge W i k) (g : Edge W j k) :
    H W i k * quad W i k j = H W i j * quad W i j k +
      correction W i j k * (linear W i j k + correction W i j k) := by
  simp only [quad,Rank2.Prime.path_eq,determinant,correction,linear,h.reverse e,
    h.reverse (h.back e),h.reverse f,h.reverse (h.back f),h.reverse g,h.reverse (h.back g),
    h.swap i j,h.swap i k,h.swap j k,h.opposite g]
  ring

theorem locked (h : Standard W) (hf : Full W) (hn : Far W i j) : Locked W i j :=
  h.locked_iff.mpr (.inl (hf hn))

theorem neighbor_swap (hw : Silent W (Support.all m)) (hf : Full W)
    (e : Edge W i j) (f : Edge W i k) (g : Edge W j k) (t : Edge W i l)
    (a : Far W k l) (b : Far W j l) :
    H W i k * P W l j = correction W i j k + H W i j * P W l k ∧
    H W i k * R W j l = correction W i j k + H W i j * R W k l := by
  have h := hw.standard
  have α := locked h hf a
  have β := locked h hf b
  obtain ⟨α',β'⟩ := hw.components rfl rfl rfl α.symm (h.noEdge b.2) (h.back g)
  have t₁ := hw.first_zero rfl rfl rfl α.symm (k := i)
  have t₂ := hw.first_zero rfl rfl rfl β.symm (k := i)
  have t₃ := hw.first_zero rfl rfl rfl α (k := i)
  have t₄ := hw.first_zero rfl rfl rfl β (k := i)
  simp only [Rank2.Prime.first,α',β',h.swap i j,h.swap i k,h.swap i l,
    h.reverse (h.back e),h.reverse (h.back f)] at t₁ t₂ t₃ t₄
  constructor <;> unfold correction <;> apply mul_left_cancel₀ t
  · linear_combination H W i k * t₂ - H W i j * t₁
  · linear_combination H W i j * t₃ - H W i k * t₄

theorem Id.swap (hh : Id W i k j l) (hw : Silent W (Support.all m)) (hf : Full W)
    (e : Edge W i j) (f : Edge W i k) (g : Edge W j k) (t : Edge W i l)
    (a : Far W k l) (b : Far W j l) : Id W i j k l := by
  obtain ⟨t₁,t₂⟩ := neighbor_swap hw hf e f g t a b
  have h₁ := hh.fst
  rw [linear_swap hw.standard e f,mul_add,t₁,t₂] at h₁
  have h₂ := hh.snd
  have hl : linear W i j k = H W i j * (P W l k + R W k l) := by linear_combination h₁
  refine ⟨hl,?_⟩
  apply mul_left_cancel₀ e
  have hq := quad_swap hw.standard e f g
  rw [h₂,←mul_assoc,←mul_assoc, mul_right_comm (H W i k) (H W i k),mul_assoc _ _ (R W j l),
    t₁,t₂,hl] at hq
  linear_combination -hq

end Rank2.Internal.Pulse
