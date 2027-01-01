import FastLDMI.TimeSplit.Orientation

/-!
# Mixed ordinary and exceptional updates

Each exceptional update has an arbitrary output range. Other updates
must vanish off a contiguous zone. The dense algebra below is only
the specification of the two charged products.
-/

namespace FastLDMI.Sweep

open MM MM.Schur Matrix Finset TimeSplit
open scoped Matrix
noncomputable section

variable {K : Type} [Field K] {n k p m r H N u M : ℕ} {d : Bank} {ε C : ℝ}

structure Scheme (K : Type) (k n : ℕ) where
  rho : Rect K k n
  zone : Zones k n
  broad : Flags k

namespace Scheme

variable (S : Scheme K k n)

def narrow : Rect K k n := of fun i j => if S.broad i then 0 else S.rho i j
def exceptions := (mask S.broad).card

structure Good (H : ℕ) : Prop where
  intervals : Zones.Convex S.zone
  height : Zones.Bounded S.zone H
  support : Zones.Support S.zone S.narrow

def restrict (f : Fin r → Fin k) : Scheme K r n :=
  ⟨S.rho.submatrix f id, S.zone ∘ f, S.broad ∘ f⟩

omit [Field K] in
theorem count_le : S.exceptions ≤ k := (card_le_univ _).trans_eq (Fintype.card_fin _)

theorem Good.restrict {S : Scheme K k n} (g : S.Good H) (f : Fin r → Fin k)
    (j : Function.Injective f) : (S.restrict f).Good H := by
  refine ⟨fun i => g.intervals (f i),fun t => ?_,fun i => g.support (f i)⟩
  let s := mask (fun i => S.zone (f i) t)
  have w : s.image f ⊆ mask (fun i => S.zone i t) := by
    intro l h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  change s.card ≤ _
  rw [← card_image_of_injective _ j]
  exact (card_le_card w).trans (g.height _)

end Scheme

def draw (A : Rect K k n) (f : Fin r → Fin k) : Rect K r n := A.submatrix f id

variable {S : Scheme K k n} {f : Fin r → Fin k}

theorem mixed (X : Rect K k p) (c : Chosen S.broad f) :
    Xᵀ * S.rho = Xᵀ * S.narrow + (draw X f)ᵀ * draw S.rho f := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,transpose_apply]
  let a (l : Fin k) := X l i * S.rho l j
  have b : ∑ l : Fin r, draw X f l i * draw S.rho f l j = ∑ l ∈ mask S.broad, a l := by
    refine sum_bij (fun t _ => f t) (fun t _ => (c.range _).mpr ⟨t,rfl⟩)
      (fun _ _ _ _ e => c.injective e) ?_ (fun _ _ => rfl)
    intro l h
    obtain ⟨t,g⟩ := (c.range l).mp h
    exact ⟨t,mem_univ _,g⟩
  rw [b,mask,sum_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro l _
  cases h : S.broad l <;> simp [Scheme.narrow,h,a]

theorem mixed_rev (X : Rect K k p) (c : Chosen S.broad f) :
    S.rhoᵀ * X = S.narrowᵀ * X + (draw S.rho f)ᵀ * draw X f := by
  have z := congrArg Matrix.transpose (mixed X c)
  simpa only [transpose_add,transpose_mul,transpose_transpose] using z

def selected (A : Rect K n n) (q : Fin p → Fin n) : Rect K p n :=
  Matrix.of (fun i j => A (q i) j)

def crossed (S : Scheme K k n) (rows : Rect K k n) (q : Fin p → Fin n) : Rect K p n :=
  selected (rowsᵀ * S.rho - S.rhoᵀ * rows) q

theorem crossed_cell (S : Scheme K k n) (rows : Rect K k n) (q : Fin p → Fin n)
    (i : Fin p) (j : Fin n) :
    crossed S rows q i j =
      ∑ a : Fin k, (rows a (q i) * S.rho a j - S.rho a (q i) * rows a j) := by
  simp [crossed,selected,Matrix.mul_apply,sum_sub_distrib]

def combine (A : Rect K p n) (B : Rect K n p) (X Y : Rect K n p) : Rect K p n :=
  (A+Xᵀ) - (B+Y)ᵀ

theorem combined (rows : Rect K k n) (q : Fin p → Fin n) (c : Chosen S.broad f) :
    combine ((pickCols rows q)ᵀ * S.narrow) (pickCols (rowsᵀ * S.narrow) q)
      ((draw S.rho f)ᵀ * pickCols (draw rows f) q)
      ((draw rows f)ᵀ * pickCols (draw S.rho f) q) = crossed S rows q := by
  rw [crossed,mixed rows c,mixed_rev rows c]
  ext i j
  simp only [combine,Matrix.sub_apply,Matrix.add_apply,transpose_apply,selected,Matrix.of_apply,
    Matrix.mul_apply,pickCols,mul_comm]

end
end FastLDMI.Sweep
