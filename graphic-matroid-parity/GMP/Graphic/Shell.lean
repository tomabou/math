import GMP.Graphic.Level

/-!
# A local alternating equation in a shell

The original coordinate alphabet is shared by the entire hierarchy.
Positions at different dates need not be indexed by the same type.
All bounds use integers so that we may descend past level zero.
-/

namespace GMP.Graphic

open Matrix

structure Shell (A : Type) where
  I : Type
  finite : Fintype I
  decidable : DecidableEq I
  M : Mat I I
  level : I → ℤ
  day : ℤ
  prot : I → Prop
  terminal : I
  w : Vec I
  exposed : @Pinned I finite decidable M level day terminal w
  rep : Mat A I

attribute [instance] Shell.finite Shell.decidable

namespace Shell

variable {A : Type} (H : Shell A)

abbrev t : ℤ := H.level H.terminal

def out (v : Vec H.I) := H.rep *ᵥ v

def beta : Vec A := H.out H.w

def row (e : A) : Vec H.I →ₗ[Bit] Bit where
  toFun v := H.out v e
  map_add' u v := by simp [out,mulVec_add]
  map_smul' c v := by simp [out,mulVec_smul]

@[simp] theorem row_apply (e : A) (v : Vec H.I) : H.row e v = H.out v e := rfl

/-- A solution with the prescribed right-side constraints. -/
structure Valid (f : ℤ) (v : Vec H.I) : Prop where
  above : Above H.level f (H.M *ᵥ v)
  protected_zero : ∀ i, H.prot i → (H.M *ᵥ v) i = 0

abbrev Low (f : ℤ) (v : Vec H.I) := Below H.level (H.day-f) v

abbrev Small (v : Vec H.I) := Below H.level (H.t-1) v

/-- The two conditions needed on the original-coordinate reader. -/
def ReadsLow (e : A) : Prop :=
  ∀ f, H.t < f → H.day-f < H.t → ∀ v, H.Valid f v → H.Low f v → H.out v e = 0

structure Reader (e : A) : Prop where
  one : H.beta e = 1
  low : H.ReadsLow e

variable {H} {e : A} {f j : ℤ} {v : Vec H.I}

theorem valid_w (H : Shell A) (f : ℤ) : H.Valid f H.w := by
  constructor
  · rw [H.exposed.null]
    exact fun _ h => (h rfl).elim
  · rw [H.exposed.null]
    exact fun _ _ => rfl

theorem Valid.sub (h : H.Valid f v) (α : Bit) : H.Valid f (v - α • H.w) := by
  constructor
  · rw [mulVec_sub, mulVec_smul, H.exposed.null, smul_zero, sub_zero]
    exact h.above
  · rw [mulVec_sub, mulVec_smul, H.exposed.null, smul_zero, sub_zero]
    exact h.protected_zero

theorem out_sub (H : Shell A) (v : Vec H.I) (α : Bit) :
    H.out (v - α • H.w) = H.out v - α • H.beta := by
  simp only [out,beta,mulVec_sub,mulVec_smul]

/-- Above the kernel but below the complementary date, a low solution
can only be read outside the canonical region. -/
theorem reads_last (h : ∀ i, H.rep e i ≠ 0 → H.t ≤ H.level i ∨
      H.day-H.t ≤ H.level i) : H.ReadsLow e := by
  intro f hf ht v _ low
  apply Finset.sum_eq_zero
  intro i _
  by_cases z : H.rep e i = 0
  · exact mul_eq_zero_of_left z _
  · have hi := h i z
    exact mul_eq_zero_of_right _ (low i (by omega))

theorem ReadsLow.decompose (h : H.ReadsLow e) (hf : H.t < f)
    (ht : H.day-f < H.t) (ok : H.Valid f v) :
    H.out v e = v H.terminal * H.beta e := by
  have hz := h f hf ht _ (ok.sub (v H.terminal)) (H.exposed.normalized_sub ok.above)
  rw [out_sub, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at hz
  exact hz

theorem Reader.get (h : H.Reader e) (hf : H.t < f)
    (ht : H.day-f < H.t) (ok : H.Valid f v) :
    H.out v e = v H.terminal := by
  rw [h.low.decompose hf ht ok,h.one,mul_one]

theorem Small.at_terminal (h : H.Small v) : v H.terminal = 0 :=
  h H.terminal (by unfold t; omega)

theorem Low.toSmall (h : H.Low f v) (lt : H.day-f < H.t) : H.Small v := by
  intro i hi
  exact h i (by omega)

theorem Valid.small_low (h : H.Valid f v) (s : H.Small v) : H.Low f v :=
  H.exposed.normalized h.above (Small.at_terminal s)

theorem Valid.low (h : H.Valid f v) (lt : H.t ≤ H.day-f) : H.Low f v :=
  H.exposed.all_low h.above lt

/-- A child contributes to its parent's top slice only through the kernel. -/
theorem Valid.boundary (h : H.Valid f v) (h₁ : H.day-f < j)
    (h₂ : Below H.level j v) (i : H.I) (hi : H.level i = j) :
    v i = if H.t = j then v H.terminal * H.w i else 0 := by
  rw [H.exposed.high_only h.above i (by omega)]
  split
  · rfl
  · by_cases l : H.t < j
    · exact mul_eq_zero_of_right _ (H.exposed.kernel_level i (hi ▸ l))
    · exact mul_eq_zero_of_left (h₂ H.terminal (show j < H.t by omega)) _

/-- If the physical query names the bud of a child, its internal
contribution is also zero at the exceptional complementary level. -/
theorem Valid.bud_zero (h : H.Valid f v) (h₁ : H.day-f < j) (h₂ : Below H.level j v)
    (lt : j < H.t) (bottom : ∀ i, j ≤ H.level i) : v = 0 := by
  have hz : v H.terminal = 0 := h₂ H.terminal lt
  funext i
  exact H.exposed.normalized h.above hz i (h₁.trans_le (bottom i))

end Shell
end GMP.Graphic
