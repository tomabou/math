import Rank2.Internal.Pair
import Rank2.Internal.Frame
import Rank2.Internal.Shift

/-! Invariance of an absent directed interaction under further moves. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Transfer Pencil

variable {K : Type} [Field K] {m : ℕ} {s w : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {F G : Frames m K}
    {i j : Fin m}

def wedge (C : Mid m K) (b : Right m K) (i j : Fin m) : K :=
  b (i,0) () * (block C i j * col b j) 1 () -
  b (i,1) () * (block C i j * col b j) 0 ()

def FixedZero (C : Mid m K) (b : Right m K) (s : Support m) (i j : Fin m) : Prop :=
  ∀ (L : Type) [Field L] (f : K →+* L) (x : Fin m → L), Supported s x →
    ∀ S : Mid m L, Resolves (C.map f) (scales x) S →
      wedge (advance (C.map f) S) (moveR (C.map f) S (b.map f)) i j = 0

def Persistent (C : Mid m K) (b : Right m K) (s : Support m) : Prop :=
  ∀ i j, i ≠ j → s i = true → s j = true → wedge C b i j = 0 → FixedZero C b s i j

theorem FixedZero.mono (h : FixedZero C b s i j) (hs : w ≤ s) : FixedZero C b w i j :=
  fun _ _ f x hx S hr => h _ f x (hx.mono hs) S hr

theorem Persistent.mono (h : Persistent C b s) (hs : w ≤ s) : Persistent C b w :=
  fun i j hij hi hj he =>
    (h i j hij (Support.of_true hs hi) (Support.of_true hs hj) he).mono hs

theorem wedge_right (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) :
    a () (i,1) * wedge C b i j = b (i,0) () * hit a C b i j -
      direct a b i * (block C i j * col b j) 0 () := by
  simp only [wedge,hit,direct,Matrix.mul_apply,Fin.sum_univ_two,row_apply,col_apply]
  ring

theorem wedge_left (a : Left m K) (C : Mid m K) (b : Right m K) (i j : Fin m) :
    a () (i,0) * wedge C b i j = direct a b i * (block C i j * col b j) 1 () -
      b (i,1) () * hit a C b i j := by
  simp only [wedge,hit,direct,Matrix.mul_apply,Fin.sum_univ_two,row_apply,col_apply]
  ring

theorem wedge_of_hit (ha : row a i ≠ 0) (h : direct a b i = 0) (he : hit a C b i j = 0) :
    wedge C b i j = 0 := by
  rcases row_nonzero ha with h0 | h1
  · apply (mul_eq_zero.mp _).resolve_left h0
    simp [wedge_left,h,he]
  · apply (mul_eq_zero.mp _).resolve_left h1
    simp [wedge_right,h,he]

theorem hit_of_wedge (hb : col b i ≠ 0) (h : direct a b i = 0) (he : wedge C b i j = 0) :
    hit a C b i j = 0 := by
  rcases col_nonzero hb with h0 | h1
  · have hh := wedge_right a C b i j
    simp only [he,h,mul_zero,zero_mul,sub_zero] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_left h0
  · have hh := wedge_left a C b i j
    simp only [he,h,mul_zero,zero_mul,zero_sub,eq_neg_iff_add_eq_zero,zero_add] at hh
    exact (mul_eq_zero.mp hh).resolve_left h1

theorem silent (ha : Active a b s) (hs : ∀ i, s i = true → Single a C b i)
    (hh : ∀ i j, s i = true → s j = true → hit a C b i j = 0) :
    Local a C b s := by
  let F := axes a b
  let G := coords a b
  have hf : Framed a b s F G := by
    refine ⟨?_,fun _ _ _ => rfl,fun _ _ _ => rfl⟩
    exact fun i hi => mul_eq_one_comm.mp ((hs _ hi).axes_inv (ha i hi).1 (ha i hi).2)
  have he (i j) (hi : s i = true) (hj : s j = true) : cells F C G i j 1 0 = 0 := by
    rw [← hf.hit C hi hj,hh _ _ hi hj]
  have h3 (i j k) (hi : s i = true) (hj : s j = true) (hk : s k = true) :
      triple a C b i j k = 0 := by
    rw [hf.triple C hi hj hk]
    simp [Matrix.mul_apply,Fin.sum_univ_two,he i j hi hj,he j k hj hk]
  have h4 (i j k l) (hi : s i = true) (hj : s j = true) (hk : s k = true)
      (hl : s l = true) : quadruple a C b i j k l = 0 := by
    rw [hf.quadruple C hi hj hk hl]
    simp [Matrix.mul_apply,Fin.sum_univ_two,he i j hi hj,he j k hj hk,he k l hk hl]
  refine ⟨hs,?_⟩
  intro i j _ hi hj
  constructor
  · simp [mixed,hh _ _ hi hj,hh _ _ hj hi]
  · simp [cubic,h3 _ _ _ hi hi hj,h3 _ _ _ hi hj hi,h3 _ _ _ hj hi hi]
  · simp [cubic,h3 _ _ _ hj hj hi,h3 _ _ _ hj hi hj,h3 _ _ _ hi hj hj]
  · simp [quartic,h4 _ _ _ _ hi hi hj hj,h4 _ _ _ _ hi hj hi hj,h4 _ _ _ _ hi hj hj hi,
      h4 _ _ _ _ hj hi hi hj,h4 _ _ _ _ hj hi hj hi,h4 _ _ _ _ hj hj hi hi]

end Rank2.Internal
