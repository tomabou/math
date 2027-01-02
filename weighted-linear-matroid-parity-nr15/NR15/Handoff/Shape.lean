import NR15.Handoff.Pay

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}


/-- All dimensions are the actual panel dimensions or common upper bounds. -/
structure Shape (p : Mouth.Scale) (χ : Fin n → Bool) (b H N h J : ℕ) : Prop where
  color : Mouth.FitsRows χ b
  low : 0 < b
  height : 0 < H
  wide : n ≤ N
  tall : H ≤ N
  box : b ≤ H * H
  slab : N*H ≤ J*h
  cut : h ≤ p.2.2
  mark : b = p.2.1
  dark : b ≤ 2*p.1.2
  unit : n ≤ p.1.1

namespace Shape
variable (q : Shape p χ b H N h J)
include q

theorem black : b ≤ n := q.color.1
theorem pos : 1 ≤ n := q.low.trans_le q.black

theorem many (w : t ≤ H) (e : l ≤ b) : Space p χ n l t H N h J :=
  ⟨⟨le_rfl,fun _ j _ _ => j.isLt⟩,q.pos,q.height,w,q.wide,q.tall,
    e.trans (q.black.trans q.wide),(min_le_left ..).trans (e.trans q.box),
    .inl (e.trans q.dark),q.slab,q.cut⟩

theorem few (w : t ≤ H) (e : l ≤ n) : Space p χ b l t H N h J :=
  ⟨q.color,q.low,q.height,w,q.wide,q.tall,e.trans q.wide,
    (min_le_right ..).trans q.box,.inr ⟨q.mark.le,e.trans q.unit⟩,q.slab,q.cut⟩

theorem fee (m : Marked S f) :
    n * (ids f b).1 + b * (ids f n).1 ≤ Mouth.mass p S :=
  charges m q.black q.unit q.mark q.dark

end Shape

def charge (p : Mouth.Scale) (h : ℕ) (κ : Spin.Archive F (Fin n)) (X : List (Fin n))
    (z z' : Cabinet F) (c : Deck F n) (σ : Fin n → ℤ)
    (L L' : List (Stroke F n)) (J N t : ℕ) :=
  N * (t+1) + Volume.cost p h κ X (deck n z) (deck n z') c σ L L' J

def bid (δ : ℝ) (N H q : ℕ) := Volume.rate δ N H * q

theorem bid_mono {m : ℕ} (d₀ : 0 ≤ δ) (h₀ : 0 < H) (w : m ≤ k) :
    bid δ N H m ≤ bid δ N H k :=
  mul_le_mul_of_nonneg_left (Nat.cast_le.mpr w) (zero_le_one.trans (Volume.rate_pos d₀ h₀ _))

theorem bid_ge {m : ℕ} (d₀ : 0 ≤ δ) (h₀ : 0 < H) (w : m ≤ k) :
    (m:ℝ) ≤ bid δ N H k :=
  (Nat.cast_le.mpr w).trans (le_mul_of_one_le_left (by positivity) (Volume.rate_pos d₀ h₀ _))


end NR15.Handoff
