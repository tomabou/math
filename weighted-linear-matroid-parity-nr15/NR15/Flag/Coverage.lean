import NR15.Flag.Multiply
import NR15.Flag.GateTake
import NR15.Flag.GateAdvance
import NR15.Flag.PricePath

/-! LF5 to the actual interval-product code. Each hit in one column
comes from one stage of a cell. The two endpoints per cell may be
exceptional and have no response condition. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly
open Finset

variable {F : Type} {D : Type*} [Field F]
  {x : Task F} {n p j : ℕ} {S : Finset D}

def touched (x : Task F) (i t : ℕ) := (x.1.2.1 i t).1 = true
instance (x : Task F) (i t : ℕ) : Decidable (touched x i t) :=
  inferInstanceAs (Decidable ((x.1.2.1 i t).1 = true))

/-- A chain records only the interfaces between consecutive posts
of the flag. `Pf.Tag.Setting.single_step` proves the required transition for
the actual restriction of a marked label through one layer. -/
structure Path (n L : ℕ) (cost : ℕ → ℕ) (hit : ℕ → Prop) where
  X : ℕ → Type
  prior : ∀ j, X j → Prop
  start : X n
  advance : ∀ i < n, ∀ x : X (i+1),
    ∃ y : X i, Pf.Tag.Setting.Advance L (cost i) (hit i) (prior i y) (prior (i+1) x)

/-- An interior traversal uses either the order valuation or a
level-one interval ordered by local price. -/
def Walk (n L : ℕ) (cost : ℕ → ℕ) (hit : ℕ → Prop) :=
  Nonempty (Path n L cost hit) ∨ (L = 1 ∧ Nonempty (Price.Path n cost hit))

/-- A cell uses an initial endpoint, an interior block, and a final
endpoint. The two endpoints can coincide on a very short cell. -/
structure Record (x : Task F) (S : Finset D) where
  len : D → ℕ
  first : D → ℕ
  last : D → ℕ
  slot : D → ℕ → ℕ
  use : D → ℕ → ℕ
  every : ∀ i < rows x.1, ∀ t < stages x.1, touched x i t →
    ∃ d ∈ S, t = first d ∨ t = last d ∨ ∃ j < len d, slot d j = t
  crossed : ∀ i < rows x.1, ∀ d ∈ S,
    Walk (len d) (level x) (use d) (fun j => touched x i (slot d j))

namespace Record
variable (r : Record x S)

def interior (i : ℕ) (d : D) :=
  (range (r.len d)).filter (fun j => touched x i (r.slot d j))

def together (i : ℕ) (d : D) :=
  insert (r.first d) (insert (r.last d) ((r.interior i d).image (r.slot d)))

def marks (d : D) := ∑ j ∈ range (r.len d), r.use d j

theorem interior_bound (v : j < rows x.1) (d : D) (u : d ∈ S) :
    level x * #(r.interior j d) ≤ 7*level x + 8*r.marks d := by
  rcases r.crossed j v d u with q|⟨h,q⟩
  · obtain ⟨a⟩ := q
    have w := Pf.Tag.Setting.Advance.overlap (prior:=a.prior)
      (hit:=fun k => touched x j (r.slot d k)) a.advance a.start
    unfold interior marks
    omega
  obtain ⟨a⟩ := q
  rw [h,one_mul,mul_one]
  convert a.overlap using 2
  ext t
  simp [interior]
  rfl

theorem together_bound (v : j < rows x.1) (d : D) (u : d ∈ S) :
    level x * #(r.together j d) ≤ 9*level x + 8*r.marks d := by
  have z : #(r.together j d) ≤ #(r.interior j d)+2 := by
    apply (card_insert_le ..).trans
    exact Nat.succ_le_succ ((card_insert_le ..).trans (Nat.succ_le_succ card_image_le))
  have b := Nat.mul_le_mul_left (level x) z
  rw [mul_add] at b
  have w := r.interior_bound v d u
  omega

theorem bound [DecidableEq D] (v : j < rows x.1) :
    level x * #(hits (x.1.2.1 j) (stages x.1)) ≤
      level x * (9*S.card) + 8 * ∑ d ∈ S, r.marks d := by
  have a : hits (x.1.2.1 j) (stages x.1) ⊆ S.biUnion (r.together j) := by
    intro t ht
    obtain ⟨b,h⟩ := mem_filter.mp ht
    obtain ⟨d,u,z⟩ := r.every j v t (mem_range.mp b) h
    refine mem_biUnion.mpr ⟨d,u,?_⟩
    rcases z with c|c|⟨k,hk,eq⟩
    · rw [c]; exact mem_insert_self ..
    · rw [c]; exact mem_insert_of_mem (mem_insert_self ..)
    · rw [← eq] at h ⊢
      exact mem_insert_of_mem (mem_insert_of_mem
        (mem_image_of_mem _ (mem_filter.mpr ⟨mem_range.mpr hk,h⟩)))
  apply (Nat.mul_le_mul_left _ ((card_le_card a).trans card_biUnion_le)).trans
  rw [mul_sum]
  apply (sum_le_sum fun d u => r.together_bound v d u).trans
  rw [sum_add_distrib,sum_const]
  rw [← mul_sum]
  simp
  exact le_of_eq (by ring)

end Record

end NR15.Flag.Assembly
