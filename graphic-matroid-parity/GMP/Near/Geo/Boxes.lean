import GMP.Near.Geo.Bits
import GMP.Near.Micro.Strings

/-!
# Products of dyadic intervals in any fixed dimension

A level number records one height per coordinate. A box number
records one interval per height. The box and its number both
refer to a single immutable sorted block.
-/

namespace GMP.Near.Geo

open GMP.Near.Micro

def levels (k h : ℕ) := (h+2)^k
def base (h : ℕ) := 2*2^h+2
def boxes (k h : ℕ) := base h^k
def height (h t i : ℕ) := Micro.field (h+2) t i

def product (f : ℕ → ℕ → ℕ) (k h t : ℕ) (v : ℕ → ℕ) :=
  Micro.encode (base h) (fun i => f (v i) (height h t i)) k

def bucket := product point
def target := product sibling

variable {k h t : ℕ} {u v a : ℕ → ℕ}

theorem height_lt (h t i : ℕ) : height h t i < h+2 := Nat.mod_lt _ (Nat.succ_pos _)

theorem bucket_lt (t : ℕ) (hu : ∀ i < k, u i < 2^h) : bucket k h t u < boxes k h :=
  encode_lt (Nat.succ_pos _) (fun j hj => point_lt (hu j hj) _)

theorem target_lt (t : ℕ) (hv : ∀ i < k, v i ≤ 2^h) : target k h t v < boxes k h :=
  encode_lt (Nat.succ_pos _) (fun j hj => sibling_lt (hv j hj) _)

theorem box_cover (hu : ∀ i < k, u i < 2^h) (hv : ∀ i < k, v i ≤ 2^h) :
    ∃ t < levels k h, bucket k h t u = target k h t v := by
  have existence (i : ℕ) : ∃ j < h+2, i < k → point (u i) j = sibling (v i) j := by
    by_cases hi : i < k
    · obtain ⟨j,hj,ok⟩ := cross (hu i hi) (hv i hi)
      exact ⟨j,hj,fun _ => ok⟩
    exact ⟨0,Nat.succ_pos _,fun lt => (hi lt).elim⟩
  choose a ha yes using existence
  have valid := fun i (_ : i < k) => ha i
  refine ⟨Micro.encode (h+2) a k,encode_lt (Nat.succ_pos _) valid,?_⟩
  apply encode_eq
  intro i hi
  dsimp only [height]
  rw [field_encode (Nat.succ_pos _) valid hi]
  exact yes i hi

theorem box_side (hu : ∀ i < k, u i < 2^h) (hv : ∀ i < k, v i ≤ 2^h)
    (eq : bucket k h t u = target k h t v) (i : ℕ) (hi : i < k) :
    u i < v i ↔ Micro.digit (2*v i) (height h t i) = 1 := by
  let p := fun j => point (u j) (height h t j)
  let q := fun j => sibling (v j) (height h t j)
  have fit : ∀ j < k, p j < base h := fun j hj => point_lt (hu j hj) _
  have bound : ∀ j < k, q j < base h := fun j hj => sibling_lt (hv j hj) _
  change Micro.encode (base h) p k = Micro.encode (base h) q k at eq
  have same := (field_encode (Nat.succ_pos _) fit hi).symm.trans
    ((congrArg (fun x => Micro.field (base h) x i) eq).trans
      (field_encode (Nat.succ_pos _) bound hi))
  exact side same

theorem uniform (hu : ∀ i < k, u i < 2^h) (ha : ∀ i < k, a i < 2^h)
    (hv : ∀ i < k, v i ≤ 2^h)
    (one : bucket k h t u = target k h t v) (two : bucket k h t a = target k h t v)
    (i : ℕ) (hi : i < k) : u i < v i ↔ a i < v i :=
  (box_side hu hv one i hi).trans (box_side ha hv two i hi).symm

end GMP.Near.Geo
