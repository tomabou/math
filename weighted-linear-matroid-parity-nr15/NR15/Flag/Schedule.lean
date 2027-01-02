import NR15.Flag.Coverage

/-!
LF9. Batch all calls at one fixed scale and one fixed recursion level.
The program gets an ordinary array of tasks. In the proof it is charged
once per creation or retirement block and once per off-chain visit.
-/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly
open NR53 Finset

variable {F : Type} [Field F] [DecidableEq F] {J : Type*} {δ : ℝ}
  {n M r : ℕ} {S : Finset Cell} {A B : ℕ → ℕ} {p : Cell → ℕ}

abbrev Jobs (F : Type) := ℕ × Mem (Task F)
def output (z : Jobs F) := tab (fun _ _ => 0) z.1 (fun i => run (z.2 i))
def count (S : Finset Cell) (i : ℕ) := 9 * (portions S i).card
def visits (S : Finset Cell) (p : Cell → ℕ) (i : ℕ) := ∑ d ∈ portions S i, p d

/-- No interval or charge data is included in Jobs. A proof may use
future retirement choices, even when the corresponding operation was
issued strictly before those choices became available. -/
structure Schedule (z : Jobs F) (n M r : ℕ) (S : Finset Cell)
    (A B : ℕ → ℕ) (p : Cell → ℕ) where
  index : S.image Prod.fst = range z.1
  stack : NoCorner S
  weight : ∀ u ∈ S, A u.1 ≤ B u.2
  positive : 0 < r
  table : ∀ i < z.1, rows (z.2 i).1 * cols (z.2 i).1 ≤ n*A i
  prepare : ∀ i < z.1, rows (z.2 i).1 * (stages (z.2 i).1 + 1) ≤ n*A i
  limit : ∀ i < z.1, side (z.2 i) ≤ r
  fixed : ∀ i < z.1, scale (z.2 i) = M
  xPos : ∀ i < z.1, 0 < cols (z.2 i).1
  yPos : ∀ i < z.1, 0 < rows (z.2 i).1
  xLe : ∀ i < z.1, cols (z.2 i).1 ≤ n
  yLe : ∀ i < z.1, rows (z.2 i).1 ≤ n
  pos : 0 < M
  unit : ∀ i < z.1, 0 < level (z.2 i)
  thin : r ≤ M*M
  sources : ∀ i < z.1, rank (z.2 i).1 ≤ span (z.2 i)
  legal : ∀ i < z.1, LegalRows (z.2 i).1
  ranges : ∀ i < z.1, Convex (z.2 i).1
  record : ∀ i < z.1, Record (z.2 i) (portions S i)
  use : ∀ i, ∀ h : i < z.1, ∀ d ∈ portions S i, (record i h).marks d ≤ p d

def total (δ : ℝ) (n M r : ℕ) (S : Finset Cell) (A B : ℕ → ℕ) (p : Cell → ℕ) :=
  1 + (r:ℝ)^δ *
    ((15*n*((∑ i ∈ S.image Prod.fst, A i) + ∑ j ∈ S.image Prod.snd, B j)
      + 16*n*M*(∑ d ∈ S, p d) : ℕ):ℝ)

namespace Schedule
variable {z : Jobs F} {i j k : ℕ} (s : Schedule z n M r S A B p)

include s

theorem plan (h : i < z.1) : Plan (z.2 i) n (count S i) (8*visits S p i) := by
  refine ⟨s.xPos i h,s.yPos i h,s.xLe i h,s.yLe i h,(s.fixed i h).symm ▸ s.pos,
    s.unit i h,?_,s.sources i h,s.legal i h,s.ranges i h,?_⟩
  · rw [s.fixed _ h]
    exact (s.limit _ h).trans s.thin
  · intro j hj
    exact ((s.record i h).bound hj).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (sum_le_sum (s.use i h))) _)

theorem correct (h : i < z.1) (u : j < rows (z.2 i).1) (v : k < cols (z.2 i).1) :
    output z i j k = applies (z.2 i).1 j k := by
  rw [output,tab_in _ _ h]
  exact (s.plan h).correct u v

theorem occupied (h : i < z.1) : 1 ≤ (portions S i).card := by
  have a : i ∈ S.image Prod.fst := s.index.symm ▸ mem_range.mpr h
  obtain ⟨d,v,e⟩ := mem_image.mp a
  exact card_pos.mpr ⟨d,mem_filter.mpr ⟨v,e⟩⟩

theorem one (d : 0 ≤ δ) (h : i < z.1) :
    fee δ (z.2 i) n (count S i) (8*visits S p i) ≤
    (r:ℝ)^δ * ((15*n*(A i * (portions S i).card) + 16*n*M*visits S p i:ℕ):ℝ) := by
  let x := z.2 i
  let a := (portions S i).card
  have l : rows x.1 * (stages x.1 + 1) +
      cells x n (count S i) (8*visits S p i) ≤ 15*n*(A i*a)+16*n*M*visits S p i := by
    have b := s.table i h
    have y := s.prepare i h
    have r := Nat.mul_le_mul_left (n*A i) (show 1 ≤ a from s.occupied h)
    have f := Nat.mul_le_mul_right (9*a+5) b
    unfold cells count
    dsimp [x] at *
    rw [s.fixed i h]
    dsimp [a] at *
    linarith only [y,r,f]
  let t := (rows x.1 * (stages x.1 + 1):ℕ)
  have eq : setup x.1 = t := by unfold t setup; push_cast; rfl
  change setup x.1 + (side x:ℝ)^δ * cells x n (count S i) (8*visits S p i) ≤ _
  rw [eq]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr l) (by positivity : 0 ≤ (r:ℝ)^δ))
  rw [Nat.cast_add,mul_add]
  exact add_le_add
    (le_mul_of_one_le_left (by positivity)
      (Real.one_le_rpow (Nat.one_le_cast.mpr s.positive) d))
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) (Nat.cast_le.mpr (s.limit i h)) d) (by positivity))

theorem sum (d : 0 ≤ δ) :
    (∑ i ∈ range z.1, fee δ (z.2 i) n (count S i) (8*visits S p i))
      ≤ total δ n M r S A B p := by
  apply (sum_le_sum fun i hi => s.one d (mem_range.mp hi)).trans
  unfold total
  apply le_trans _ (le_add_of_nonneg_left zero_le_one)
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Nat.cast_sum]
  apply Nat.cast_le.mpr
  rw [← s.index,sum_add_distrib,← mul_sum,← mul_sum,sum_capacity]
  unfold visits
  rw [sum_portions]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (s.stack.weight (fun x => A x.1) A B (fun _ _ => le_rfl) s.weight)) _

end Schedule

theorem paid_output (d : 0 < δ) (z : J → Jobs F) (n M r : J → ℕ)
    (S : J → Finset Cell) (A B : J → ℕ → ℕ) (p : J → Cell → ℕ)
    (s : ∀ j, Schedule (z j) (n j) (M j) (r j) (S j) (A j) (B j) (p j)) :
    Paid F z (fun j => output (z j))
      (fun j => total δ (n j) (M j) (r j) (S j) (A j) (B j) (p j)) := by
  let T := fun j => total δ (n j) (M j) (r j) (S j) (A j) (B j) (p j)
  let m := fun j => (z j).1
  let U := fun j i => fee δ ((z j).2 i) (n j) (count (S j) i) (8*visits (S j) (p j) i)
  have ht : Budget T := fun _ => le_add_of_nonneg_right (by positivity)
  have hu : ∀ j i, i < m j → 1 ≤ U j i :=
    fun j i h => ((s j).plan h).budget δ
  refine Paid.sumTab (n:=m) (U:=U) (f:=fun j i => run ((z j).2 i)) ht hu
    1 (fun j => by rw [Nat.cast_one,one_mul]; exact (s j).sum d.le)
    (Fixed.var.fst.paid z ht) ((Fixed.lit 0).empty.empty.paid z ht) ?_
  let v := fun j : Tick m => (z j.1,j.2.val)
  have a := Fixed.var (F:=F) (X:=Jobs F × ℕ)
  have b : Budget (fun j : Tick m => U j.1 j.2.val) :=
    fun j => hu j.1 j.2.val j.2.isLt
  exact ((a.fst.snd.get a.snd).paid v b).seq
    (paid_run d _ _ _ _ (fun j => (s j.1).plan j.2.isLt))

end NR15.Flag.Assembly
