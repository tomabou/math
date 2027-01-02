import NR15.Tier.FamilyMetric
import NR15.Tier.BatchBound
import NR53.RatioNatural

/-!
A numerical batch of odd inputs. The slot map is built from just the
labels in the batch. One extra slot is reserved for the forced pair,
and it is inactive when the trial reads white coordinates.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Builder
open NR53 NR53.Skew NR15.Tier.Stream Compare Matrix Finset

structure Layout (F : Type) where
  x : Input F
  n : ℕ
  w : Index
  V : Grid Bool

abbrev Job (F : Type) := Input F × ℕ × Index × Grid Bool

namespace Layout
variable {F : Type} (y : Layout F)

def raw : Job F := (y.x,y.n,y.w,y.V)
def d := y.w.1
def q := rows y.x + 2*(y.d+1)
def b := y.d.sqrt+1
def orig (k : ℕ) := if k < y.d then y.w.2.1 k else limit y.x
def pos (k : ℕ) := if k < limit y.x then y.w.2.2 k else y.d

def encode (j : ℕ) := 2*y.pos (j/2) + j%2
def decode (j : ℕ) := 2*y.orig (j/2) + j%2

def bit (i k : ℕ) := if k < y.d then y.V i (y.w.2.1 k) else false
def keep (i k : ℕ) := if k < y.d then y.V i (y.w.2.1 k) else white y.x
def active (i r : ℕ) :=
  if r < rows y.x then true else y.keep i ((r-rows y.x)/2)

def wordData := grid false y.n (y.b*y.b) y.bit
def maskData := grid false y.n y.q y.active

variable [Field F]

def top (i j : ℕ) :=
  if i < rows y.x then
    if j < rows y.x then 0 else value y.x i (y.decode (j-rows y.x))
  else 0

def matrix := rectangle y.q y.q (fun i j => y.top i j - y.top j i)

abbrev batch : Batch F := ⟨y.n,y.q,y.b,y.matrix,y.wordData,y.maskData⟩

omit [Field F] in
theorem square : y.d ≤ y.b*y.b := (Nat.lt_succ_sqrt _).le

omit [Field F] in
theorem square_le : y.b*y.b ≤ 4*(y.d+1) := by
  have h := Nat.sqrt_le y.d
  have h' := Nat.sqrt_le_self y.d
  unfold b
  rw [Nat.succ_mul,Nat.mul_succ]
  omega

omit [Field F] in
theorem rows_le : rows y.x ≤ y.q := Nat.le_add_right _ _

omit [Field F] in
theorem qpos : 0 < y.q := by unfold q; omega

theorem alt : Alt y.batch.A := by
  let M : Matrix (Fin y.q) (Fin y.q) F := Matrix.of fun i j => y.top i.val j.val
  have e : y.batch.A = M - Mᵀ := by
    ext i j
    have p : i.val < y.q := i.isLt
    have u : j.val < y.q := j.isLt
    exact rectangle_in (fun i j => y.top i j - y.top j i) p u
  rw [e]
  intro v
  rw [sub_mulVec,dotProduct_sub,dotProduct_transpose_mulVec,dotProduct_comm,
    sub_self]

omit [Field F] in
theorem word_eq {i k : ℕ} (hi : i < y.n) (u : k < y.b*y.b) :
    y.wordData i k = y.bit i k := by simp only [wordData,grid,tab_in _ _ hi,tab_in _ _ u]

omit [Field F] in
theorem mask_eq {i r : ℕ} (hi : i < y.n) (u : r < y.q) :
    y.maskData i r = y.active i r := by simp only [maskData,grid,tab_in _ _ hi,tab_in _ _ u]

theorem variation {i j : ℕ} (hi : i < y.n) (hj : j < y.n) :
    (y.batch.variation i j).card ≤ 2 * dist y.wordData y.b i j := by
  let f := fun r : Fin y.q => (r.val - rows y.x)/2
  let m : Finset (Fin y.q) := y.batch.variation i j
  let g := fun r : Fin y.q => (f r,(r.val - rows y.x)%2)
  have changed (r : Fin y.q) (h : r ∈ m) :
      rows y.x ≤ r.val ∧ f r ∈ gaps y.wordData y.b i j := by
    have e : y.maskData i r.val ≠ y.maskData j r.val := (mem_filter.mp h).2
    rw [y.mask_eq hi r.isLt,y.mask_eq hj r.isLt,active,active] at e
    by_cases l : r.val < rows y.x
    · simp [l] at e
    simp only [ite_eq_right l] at e
    change y.keep i (f r) ≠ y.keep j (f r) at e
    have z : f r < y.d := by by_contra w; simp [keep,w] at e
    have w := z.trans_le y.square
    refine ⟨not_lt.mp l,mem_filter.mpr ⟨mem_range.mpr w,?_⟩⟩
    rw [y.word_eq hi w,y.word_eq hj w]
    simpa only [keep,bit,ite_eq_left z] using e
  have incl : m.image g ⊆ gaps y.wordData y.b i j ×ˢ range 2 := by
    intro v hv
    obtain ⟨r,h,rfl⟩ := mem_image.mp hv
    exact mem_product.mpr ⟨(changed r h).2,mem_range.mpr (Nat.mod_lt _ (by decide))⟩
  have inj : Set.InjOn g (m : Set (Fin y.q)) := by
    intro r hr s hs e
    have a := (changed _ hr).1
    have b := (changed _ hs).1
    simp only [g,f,Prod.mk.injEq] at e
    exact Fin.ext (by omega)
  have z := card_le_card incl
  rw [card_image_of_injOn inj,card_product,card_range,gap_card,mul_comm] at z
  exact z

end Layout
end NR15.Tier.Builder
