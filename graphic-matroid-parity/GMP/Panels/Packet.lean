import GMP.Panels.Cumulative
import UMP.ShellBorderGates
import UMP.ShellChainMinorGrade

/-!
# From the cumulative rectangles to a single alternating table

The row side of each rectangle occupies its smaller level. The columns
occupy the complementary level. A wiring identifies those positions
with actual entrances, exits and sources and checks entries at equal
rectangle depths. All other zeros follow from complementarity.
-/

namespace GMP.Panels

open Matrix Sum UMP.Shell.Chain UMP.Shell.Border.Cuts

/-- The direct sum of the cumulative minors, in center-to-source order. -/
structure Packet where
  Index : Type
  [finite : Fintype Index]
  [compare : DecidableEq Index]
  minor : Matrix Index Index Bit
  grade : Index → ℕ
  depth : ℕ
  low : ∀ i, grade i < depth
  same : ∀ i j, minor i j ≠ 0 → grade i = grade j
  sources : Prop

attribute [instance] Packet.finite Packet.compare

namespace Packet

def empty (sources : Prop) : Packet where
  Index := Empty
  minor := 0
  grade := Empty.elim
  depth := 0
  low := fun i => i.elim
  same := fun i => i.elim
  sources := sources

variable {X : Type} [Fintype X] [DecidableEq X]

def push (A : Matrix X X Bit) (P : Packet) : Packet where
  Index := X ⊕ P.Index
  minor := fromBlocks A 0 0 P.minor
  grade := Sum.elim (fun _ => P.depth) P.grade
  depth := P.depth + 1
  low := by
    rintro (i|i)
    · exact Nat.lt_succ_self _
    · exact (P.low i).trans (Nat.lt_succ_self _)
  same := by
    rintro (i|i) (j|j) ne
    · rfl
    · exact False.elim (ne rfl)
    · exact False.elim (ne rfl)
    · exact P.same i j ne
  sources := P.sources

theorem regular_push (A : Matrix X X Bit) (P : Packet) :
    (push A P).minor.det ≠ 0 ↔ A.det ≠ 0 ∧ P.minor.det ≠ 0 := by
  change (fromBlocks A 0 0 P.minor).det ≠ 0 ↔ _
  rw [det_fromBlocks_zero₁₂,mul_ne_zero_iff]

/-- Geometric data for a concrete minor. The order of labels on both
sides is arbitrary. No determinant or nonsingularity is assumed. -/
structure Wiring (P : Packet) (k : ℕ) (L : X → ℕ) (M : Matrix X X Bit) where
  place : P.Index ⊕ P.Index ≃ X
  depth : P.depth = k+1
  left : ∀ i, L (place (inl i)) = P.grade i
  right : ∀ i, L (place (inr i)) + P.grade i = 2*k+1
  entry : ∀ i j, P.grade i = P.grade j → M (place (inl i)) (place (inr j)) = P.minor i j

namespace Wiring

variable {P : Packet} {k : ℕ} {L : X → ℕ} {M : Matrix X X Bit} (w : P.Wiring k L M)

omit [Fintype X] [DecidableEq X] in
theorem between (tight : Complementary (2*k+1) L M) (i j : P.Index) :
    M (w.place (inl i)) (w.place (inr j)) = P.minor i j := by
  by_cases h : P.grade i = P.grade j
  · exact w.entry i j h
  · have a : P.minor i j = 0 := Classical.byContradiction (fun ne => h (P.same _ _ ne))
    rw [a]
    by_contra ne
    have b := tight _ _ ne
    rw [w.left] at b
    have := w.right j
    omega

omit [Fintype X] [DecidableEq X] in
theorem reindex (tight : Complementary (2*k+1) L M)
    (skew : ∀ i j, M i j = -M j i) :
    M.submatrix w.place w.place = alt P.minor := by
  ext i j
  rw [submatrix_apply]
  have bound := w.depth
  rcases i with i|i <;> rcases j with j|j
  · change M _ _ = 0
    by_contra ne
    have h := tight _ _ ne
    rw [w.left,w.left] at h
    have := P.low i
    have := P.low j
    omega
  · exact w.between tight i j
  · rw [skew,w.between tight j i]
    rfl
  · change M _ _ = 0
    by_contra ne
    have := tight _ _ ne
    have := P.low i
    have := P.low j
    have := w.right i
    have := w.right j
    omega

include w

theorem det (tight : Complementary (2*k+1) L M)
    (skew : ∀ i j, M i j = -M j i) :
    M.det = P.minor.det * P.minor.det := by
  rw [← det_submatrix_equiv_self w.place,w.reindex tight skew,alt_det]

theorem regular (tight : Complementary (2*k+1) L M)
    (skew : ∀ i j, M i j = -M j i) :
    M.det ≠ 0 ↔ P.minor.det ≠ 0 := by
  rw [w.det tight skew,mul_ne_zero_iff,and_self]

end Wiring
end Packet

namespace Program

def packet (n : ℕ) : (ds : List ℕ) → Matrices n ds → List (Pick n ds) → Packet
  | [] => fun a ps => .empty (Sources a (ps.flatMap fun p => [p.1.1,p.1.2]))
  | _::ds => fun a ps =>
    .push (Minor.full a.1 (ps.map firstBlock)) (packet _ ds a.2 (ps.map Prod.snd))

theorem packet_depth (n : ℕ) (ds : List ℕ) (a : Matrices n ds) (ps : List (Pick n ds)) :
    (packet n ds a ps).depth = ds.length := by
  induction ds generalizing n with
  | nil => rfl
  | cons r ds ih => exact congrArg Nat.succ (ih r a.2 (ps.map Prod.snd))

theorem packet_size (n : ℕ) (ds : List ℕ) (a : Matrices n ds) (ps : List (Pick n ds)) :
    Fintype.card (packet n ds a ps).Index = ds.length * (ps.length * 2) := by
  induction ds generalizing n with
  | nil =>
    change Fintype.card Empty = 0 * _
    rw [Fintype.card_eq_zero,Nat.zero_mul]
  | cons r ds ih =>
    change Fintype.card (Minor.Sites (ps.map firstBlock) ⊕
      (packet r ds a.2 (ps.map Prod.snd)).Index) = _
    rw [Fintype.card_sum,ih]
    erw [List.length_map Prod.snd]
    simp [Minor.Sites,Nat.succ_mul]
    exact Nat.add_comm _ _

theorem packet_spec (n : ℕ) (ds : List ℕ) (a : Matrices n ds) (ps : List (Pick n ds)) :
    Cumulative n ds a ps ↔
      (packet n ds a ps).sources ∧ (packet n ds a ps).minor.det ≠ 0 := by
  induction ds generalizing n with
  | nil =>
    change Cumulative n [] a ps ↔ Cumulative n [] a ps ∧ (0 : Matrix Empty Empty Bit).det ≠ 0
    rw [det_isEmpty]
    simp
  | cons r ds ih =>
    dsimp only [Cumulative,packet]
    erw [Packet.regular_push,ih]
    change _ ↔ (packet r ds a.2 (ps.map Prod.snd)).sources ∧ _
    tauto

theorem wired {X : Type} [Fintype X] [DecidableEq X] {k n : ℕ} {ds : List ℕ}
    {a : Matrices n ds} {ps : List (Pick n ds)} {L : X → ℕ} {M : Matrix X X Bit}
    (w : (packet n ds a ps).Wiring k L M) (tight : Complementary (2*k+1) L M)
    (skew : ∀ i j, M i j = -M j i) :
    Cumulative n ds a ps ↔ (packet n ds a ps).sources ∧ M.det ≠ 0 := by
  rw [packet_spec,w.regular tight skew]

end Program
end GMP.Panels
