import Rank2.Forest.PointJet
import Rank2.Forest.Tree

/-!
# The first exterior obstruction, (17)

If no determinant becomes nonzero after any one tree vertex moves,
the pointwise proportionality factors must coincide along each edge.
The proof uses the diagonal equations as well as both orientations.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K : Type} [Field K] {C : Mid m K} {b : Right m K} {t : Fin m → K}
    {B : Support m} {r s j : Fin m} {T : Tree B}

def Along (B : Support m) (b : Right m K) (C : Mid m K) (j : Fin m) (v : Vec K) :=
  ∃ x : K, ∀ i, B i = true → block C i j * v = x • col b i

def secondOrient (C : Mid m K) (b : Right m K) (r j : Fin m) :=
  wedge (col b r) (block C r j * (block C j j * col b j))

def Escapes (B : Support m) (b : Right m K) (C : Mid m K) (j : Fin m) :=
  ¬Along B b C j (col b j) ∨ ¬Along B b C j (block C j j * col b j)

def BadAt (C : Mid m K) (b : Right m K) (r j : Fin m) :=
  orient C b r j ≠ 0 ∨ secondOrient C b r j ≠ 0

/-- Only a diagonal pair or a stored edge must be inspected. -/
def Tree.Side (T : Tree B) (s r : Fin m) :=
  s = r ∨ T.parent s = r ∨ T.parent r = s

def Found (T : Tree B) (b : Right m K) (C : Mid m K) (j : Fin m) (t : Fin m → K) :=
  (∃ r, B r = true ∧ BadAt C b r j) ∨
    ∃ s r, B s = true ∧ B r = true ∧ T.Side s r ∧ BadAt (newC C t s) (newB C b t s) r j

theorem Found.of_badAt {s r : Fin m} (hs : B s = true) (hr : B r = true)
    (he : T.Side s r) (h : BadAt (newC C t s) (newB C b t s) r j) :
    Found T b C j t := Or.inr ⟨s,r,hs,hr,he,h⟩

theorem primary_first (C : Mid m K) (b : Right m K) (t : Fin m → K) (r s j : Fin m) :
    First t (dx t s) (orient (newC C t s) (newB C b t s) r j) (orient C b r j)
      (wedge (block C r s * col b s) (block C r j * col b j) +
        wedge (col b r)
          (block C r s * block C s j * col b j + block C r j * (block C j s * col b s))) :=
  (col_first C b t s r).wedge_eval ((block_first C t s r j).mul (col_first C b t s j))

theorem transverse (hj : col b j ≠ 0) (h : orient C b r j = 0) :
    ∃ D : K, perp (col b r) * block C r j = D • perp (col b j) := by
  apply (kernel hj).mp
  rw [Matrix.mul_assoc]
  exact h

theorem primary_eq {x y D : K}
    (hr : block C r j * col b j = x • col b r)
    (hs : block C s j * col b j = y • col b s)
    (hd : perp (col b r) * block C r j = D • perp (col b j))
    (hz : orient (newC C t s) (newB C b t s) r j = 0) :
    (y-x)*orient C b r s + D*orient C b j s = 0 := by
  have he := (primary_first C b t r s j).test (dx_ne t s) hz
  have he' (v : Vec K) : wedge (col b r) (block C r j * v) = D * wedge (col b j) v := by
    rw [wedge,← Matrix.mul_assoc,hd,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
    rfl
  rw [hr,Matrix.mul_assoc (block C r s),hs,Matrix.mul_smul,wedge_smul,
    wedge_swap (block C r s * col b s),wedge_add,wedge_smul,he'] at he
  unfold orient
  exact (show _ = _ by ring).trans he

/-- The diagonal coefficient forbids two crossed nonzero products. -/
theorem cross_scalars {x y e f D E u v : K} (hu : u ≠ 0) (hv : v ≠ 0)
    (h₁ : D*e = 0) (h₂ : (y-x)*u + D*f = 0) (h₃ : (x-y)*v + E*e = 0) :
    x = y := by
  by_contra hne
  rcases mul_eq_zero.mp h₁ with hD|he
  · rw [hD,zero_mul,add_zero] at h₂
    exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm hne)) hu h₂
  · rw [he,mul_zero,add_zero] at h₃
    exact mul_ne_zero (sub_ne_zero.mpr hne) hv h₃

theorem primary_edge {x y : K}
    (hr : block C r j * col b j = x • col b r)
    (hs : block C s j * col b j = y • col b s)
    (hj : col b j ≠ 0)
    (h₁ : orient C b r j = 0) (h₂ : orient C b s j = 0)
    (hu : orient C b r s ≠ 0) (hv : orient C b s r ≠ 0)
    (hrr : orient (newC C t r) (newB C b t r) r j = 0)
    (hrs : orient (newC C t s) (newB C b t s) r j = 0)
    (hsr : orient (newC C t r) (newB C b t r) s j = 0) :
    x = y := by
  obtain ⟨D,hD⟩ := transverse hj h₁
  obtain ⟨E,hE⟩ := transverse hj h₂
  have hh := primary_eq hr hr hD hrr
  rw [sub_self,zero_mul,zero_add] at hh
  exact cross_scalars hu hv hh (primary_eq hr hs hD hrs) (primary_eq hs hr hE hsr)

theorem primary_along (ho : T.Oriented C b) (hl : Live B b) (hj : col b j ≠ 0)
    (h : ¬Found T b C j t) : Along B b C j (col b j) := by
  have hz (i : Fin m) (hi : B i = true) : orient C b i j = 0 := by
    by_contra he
    exact h (Or.inl ⟨i,hi,Or.inl he⟩)
  have hz' (s r : Fin m) (hs : B s = true) (hr : B r = true) :
      T.Side s r → orient (newC C t s) (newB C b t s) r j = 0 := by
    intro he'
    by_contra he
    exact h (Found.of_badAt hs hr he' (Or.inl he))
  obtain ⟨x,hx⟩ := (parallel (hl _ T.mem)).mp (hz _ T.mem)
  refine ⟨x,T.descend (P := fun i => block C i j * col b j = x • col b i) hx ?_⟩
  intro i hi hn ih
  have hp := T.stays _ hi
  obtain ⟨y,hy⟩ := (parallel (hl i hi)).mp (hz i hi)
  have ex := primary_edge ih hy hj (hz _ hp) (hz i hi)
    (ho i hi hn).1 (ho i hi hn).2 (hz' _ _ hp hp (Or.inl rfl))
    (hz' _ _ hi hp (Or.inr (Or.inl rfl))) (hz' _ _ hp hi (Or.inr (Or.inr rfl)))
  exact hy.trans (by rw [ex])

end Rank2.Forest
