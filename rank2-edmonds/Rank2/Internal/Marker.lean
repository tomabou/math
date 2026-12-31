import Rank2.Internal.RankOne

/-! Two scalar equations at the marker determine the entire interface.
No coefficient spaces or formal differentiation are needed. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Cut
open Pencil Transfer

abbrev Val1 (K : Type) := Matrix Unit Unit K

variable {K L : Type} [Field K] [Field L] {m : ℕ}
    {a f r : Left m K} {b c g : Right m K} {s t u : Support m}
    {C S : Mid m K} {x : Fin m → K} {i j : Fin m} {η : K}

theorem unit_eq_zero {z : Val1 K} (h : z () () = 0) : z = 0 := by
  ext i j; cases i; cases j; exact h

theorem unit_comm (x y : Val1 K) : x*y = y*x := by
  ext i j; cases i; cases j; simp [Matrix.mul_apply,mul_comm]

structure Marker (a : Left m K) (C : Mid m K) (b c : Right m K) (r : Left m K)
    (i : Fin m) (η : K) : Prop where
  nonzero : η ≠ 0
  ab : row a i * col b i = 0
  ac : row a i * col c i = η • 1
  rb : row r i * col b i = 1
  rc : row r i * col c i = 0
  diag : ∃ δ : K, block C i i = δ • 1

theorem Marker.map (h : Marker a C b c r i η) (e : K →+* L) :
    Marker (a.map e) (C.map e) (b.map e) (c.map e) (r.map e) i (e η) := by
  obtain ⟨δ,hδ⟩ := h.diag
  refine ⟨(map_ne_zero_iff e e.injective).mpr h.nonzero,
    ?_,?_,?_,?_,δ |> e,?_⟩
  · rw [row_map,col_map,← Matrix.map_mul,h.ab,Matrix.map_zero _ (map_zero e)]
  · rw [row_map,col_map,← Matrix.map_mul,h.ac]
    ext u v; simp
  · rw [row_map,col_map,← Matrix.map_mul,h.rb,Matrix.map_one _ (map_zero e) (map_one e)]
  · rw [row_map,col_map,← Matrix.map_mul,h.rc,Matrix.map_zero _ (map_zero e)]
  · rw [block_map,hδ]
    ext p q; by_cases hh : p = q <;> simp [hh]

theorem marker_law {a r : Matrix Unit (Fin 2) K} {b c : Matrix (Fin 2) Unit K}
    {d e f : Val1 K} {δ : K}
    (hn : η ≠ 0) (hab : a*b = 0) (hac : a*c = η • 1) (hrb : r*b = 1) (hrc : r*c = 0)
    (h₁ : (a + d*r) * (b+c*e) = 0)
    (h₂ : (a + d*r) * (δ • (1 : Mat2 K) + c*f*r) * (b+c*e) = 0) :
    d = -(η • e) ∧ f = 0 := by
  have hx : (a+d*r)*c = η • 1 := by
    rw [Matrix.add_mul,hac,Matrix.mul_assoc,hrc,Matrix.mul_zero,add_zero]
  have hy : r*(b+c*e) = 1 := by
    rw [Matrix.mul_add,hrb,← Matrix.mul_assoc,hrc,Matrix.zero_mul,add_zero]
  constructor
  · rw [Matrix.mul_add,← Matrix.mul_assoc _ c,hx,Matrix.smul_mul,Matrix.one_mul,
      Matrix.add_mul,hab,Matrix.mul_assoc,hrb,Matrix.mul_one,zero_add] at h₁
    exact eq_neg_of_add_eq_zero_left h₁
  · rw [Matrix.mul_add (a+d*r),Matrix.mul_smul,Matrix.mul_one,Matrix.add_mul,
      Matrix.smul_mul,h₁,smul_zero,zero_add,
      ← Matrix.mul_assoc (a+d*r),← Matrix.mul_assoc (a+d*r),hx,
      Matrix.mul_assoc _ r,hy,Matrix.mul_one,Matrix.smul_mul,Matrix.one_mul] at h₂
    exact (smul_eq_zero.mp h₂).resolve_left hn

theorem Marker.force (h : Marker a C b c r i η) (hc : Cross C c f s t)
    (hg : Cross C g r t s) (hi : s i = true) (hr : Resolves C (scales x) S)
    (hx : Supported t x)
    (hh : Single (moveL C S a) (advance C S) (moveR C S b) i) :
    a*S*g = -(η • (f*S*b)) ∧ f*S*g = 0 := by
  obtain ⟨δ,hδ⟩ := h.diag
  have hd := unit_eq_zero hh.first
  have ht := unit_eq_zero hh.second
  rw [hg.left hi hr hx,hc.right hi hr hx] at hd ht
  rw [hc.block hg hi hr hx,hδ] at ht
  exact marker_law h.nonzero h.ab h.ac h.rb h.rc hd ht

theorem Marker.response (h : Marker a C b c r i η) (hc : Cross C c f s t)
    (hg : Cross C g r t s) (hi : s i = true) (hi' : u i = true) (ht : t ≤ u)
    (hr : Resolves C (scales x) S) (hx : Supported t x) (hv : Vanishes a C b u 0) :
    a*S*b = 0 ∧ a*S*g = -(η • (f*S*b)) ∧ f*S*g = 0 :=
  ⟨hv.atPoint x (hx.mono ht) hr,
   h.force hc hg hi hr hx ((hv.shift le_rfl (hx.mono ht) hr 0).single hi')⟩

end Rank2.Internal.Cut

