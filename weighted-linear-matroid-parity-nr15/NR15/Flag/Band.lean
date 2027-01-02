import NR15.Flag.Packing
import NR53.PaidSplit

/-! Preparation for both branches of the interval product. The planner
sees exactly the two scale arguments, the table dimensions and events.
Retirements, hit counts and side choices affect only the proof. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Assembly
open NR53 Finset Dimensions
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {T : I → ℝ} {n c p i j k : ℕ}

abbrev Task (F : Type) := Frame F × ℕ × ℕ
def scale (x : Task F) := x.2.1
def level (x : Task F) := x.2.2
def side (x : Task F) := min (cols x.1) (rows x.1)
def span (x : Task F) := scale x * level x
def stride (x : Task F) := side x / span x
def narrow (x : Task F) := side x < span x
instance (x : Task F) : Decidable (narrow x) := inferInstanceAs (Decidable (side x < span x))

/-- The interval constraint is on active sources. A row of the
coefficient matrix is allowed to become zero after cancellation. -/
def Convex (x : Frame F) :=
  ∀ k < rank x, ∀ i < rows x, ∀ j < rows x, ∀ l < rows x,
    reached (x.2.1 i) (stages x) k → reached (x.2.1 j) (stages x) k →
    i ≤ l → l ≤ j → reached (x.2.1 l) (stages x) k

structure Plan (x : Task F) (n c p : ℕ) : Prop where
  xPos : 0 < cols x.1
  yPos : 0 < rows x.1
  xLe : cols x.1 ≤ n
  yLe : rows x.1 ≤ n
  pos : 0 < scale x
  unit : 0 < level x
  thin : side x ≤ scale x * scale x
  sources : rank x.1 ≤ span x
  legal : LegalRows x.1
  ranges : Convex x.1
  overlap : ∀ i < rows x.1,
    level x * #(hits (x.1.2.1 i) (stages x.1)) ≤ level x*c+p

def cells (x : Task F) (n c p : ℕ) :=
  cols x.1*rows x.1*(c+5) + 2*n*scale x*p

def fee (δ : ℝ) (x : Task F) (n c p : ℕ) :=
  setup x.1 + (side x : ℝ)^δ * cells x n c p

def upper (x : Task F) (c p : ℕ) := (level x * c+p) / level x

variable {x : Task F}

theorem Plan.light (a : Plan x n c p) : Light x.1 (upper x c p) :=
  fun i hi => (Nat.le_div_iff_mul_le a.unit).mpr ((mul_comm ..).le.trans (a.overlap i hi))

theorem Plan.inflate (a : Plan x n c p) (h : 0 ≤ δ) :
    (cells x n c p : ℝ) ≤ (side x : ℝ)^δ * cells x n c p :=
  le_mul_of_one_le_left (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr (lt_min a.xPos a.yPos)) h)

theorem Plan.area (a : Plan x n c p) (h : 0 ≤ δ) :
    (cols x.1 : ℝ)*rows x.1 ≤ fee δ x n c p := by
  rw [← Nat.cast_mul]
  have m : cols x.1 * rows x.1 ≤ cells x n c p :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < c+5)).trans (Nat.le_add_right _ _)
  exact (Nat.cast_le.mpr m).trans ((a.inflate h).trans
    (le_add_of_nonneg_left (by unfold setup; positivity)))

theorem Plan.init (_a : Plan x n c p) (δ : ℝ) : setup x.1 ≤ fee δ x n c p :=
  le_add_of_nonneg_right (by positivity)

theorem Plan.budget (a : Plan x n c p) (δ : ℝ) : 1 ≤ fee δ x n c p :=
  (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr a.yPos)
    (by simp : (1:ℝ) ≤ stages x.1 + (1:ℝ))).trans (a.init δ)

theorem Plan.short (a : Plan x n c p) (h : 0 ≤ δ) (small : narrow x) :
    setup x.1 + ((cols x.1*rows x.1*(upper x c p+1):ℕ):ℝ) ≤ fee δ x n c p := by
  have b := Dimensions.direct (M:=scale x) a.xLe a.yLe (le_of_lt small) a.unit
    (Nat.mul_div_le (level x*c+p) (level x))
  have v : cols x.1*rows x.1*(upper x c p+1) ≤ cells x n c p := by
    apply b.trans
    apply Nat.add_le_add
    · exact Nat.mul_le_mul_left _ (by omega)
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  exact add_le_add le_rfl ((Nat.cast_le.mpr v).trans (a.inflate h))

theorem Plan.large (a : Plan x n c p) (b : ¬ narrow x) :
    Large (cols x.1) (rows x.1) (scale x) (level x) :=
  ⟨a.pos,a.unit,le_of_not_gt b,a.thin⟩

theorem fixed_side : Fixed F (side (F:=F)) := by
  have v := (Fixed.var (F:=F) (X:=Task F)).fst.fst.fst
  exact ((v.snd.atMost v.fst).by_test v.snd v.fst).congr
    (fun _ => (min_def ..).symm)

theorem fixed_span : Fixed F (span (F:=F)) := by
  have v := (Fixed.var (F:=F) (X:=Task F)).snd
  exact v.fst.times v.snd

theorem fixed_stride : Fixed F (stride (F:=F)) := fixed_side.quot fixed_span

theorem fixed_narrow : Fixed F (fun x : Task F => decide (narrow x)) :=
  fixed_side.lt fixed_span

/-- Same representation as NR53.Windows.Batch. -/
abbrev Batch (F : Type) := ((ℕ × ℕ) × ℕ × ℕ) × Grid Bool × Grid F × Grid F
def support (x : Saved F) := grid false (rank x.1) (rows x.1) (mask x)
def batch (x : Task F) : Batch F :=
  ((x.1.1.1,stride x,rank x.1),support (saved x.1),left (saved x.1),x.1.2.2)

theorem support_in (u : k < rank x.1) (v : i < rows x.1) :
    support (saved x.1) k i = true ↔ reached (x.1.2.1 i) (stages x.1) k := by
  change grid false (rank x.1) (rows x.1) (mask (saved x.1)) k i = true ↔ _
  rw [grid,tab_in _ _ u,tab_in _ _ v,mask_in v]
  exact selected ..

theorem Plan.cost_mask (a : Plan x n c p) (h : 0 ≤ δ) (b : ¬ narrow x) :
    (rank x.1:ℝ) ≤ fee δ x n c p ∧ (rows x.1:ℝ) ≤ fee δ x n c p ∧
    (rank x.1:ℝ)*rows x.1 ≤ fee δ x n c p := by
  have k := a.sources.trans ((a.large b).lo.trans (min_le_left ..))
  have x1 : (1:ℝ) ≤ cols x.1 := Nat.one_le_cast.mpr a.xPos
  have y1 : (1:ℝ) ≤ rows x.1 := Nat.one_le_cast.mpr a.yPos
  have xy := a.area h
  have t : (rank x.1:ℝ) ≤ cols x.1 := Nat.cast_le.mpr k
  exact ⟨t.trans ((le_mul_of_one_le_right (by positivity) y1).trans xy),
    (le_mul_of_one_le_left (by positivity) x1).trans xy,
    (mul_le_mul_of_nonneg_right t (by positivity)).trans xy⟩

theorem paid_support (x : I → Saved F) (b : Budget T)
    (d : ∀ i, (rank (x i).1:ℝ) ≤ T i ∧ (rows (x i).1:ℝ) ≤ T i ∧
      (rank (x i).1:ℝ)*rows (x i).1 ≤ T i) :
    Paid F x (fun i => support (x i)) T := by
  have v := (Fixed.var (F:=F) (X:=Saved F)).fst.fst
  have z := Fixed.var (F:=F) (X:=(Saved F × ℕ) × ℕ)
  exact v.snd.snd.grid v.fst.fst (.bit false)
    ((z.fst.fst.snd.get z.snd).fst.get z.fst.snd) x b d

theorem paid_batch (x : I → Task F) (n c p : I → ℕ)
    (a : ∀ i, Plan (x i) (n i) (c i) (p i)) (h : 0 ≤ δ) (b : ∀ i, ¬ narrow (x i)) :
    Paid F x (fun i => batch (x i)) (fun i => fee δ (x i) (n i) (c i) (p i)) := by
  let U := fun i => fee δ (x i) (n i) (c i) (p i)
  have u : Budget U := fun i => (a i).budget δ
  have v := Fixed.var (F:=F) (X:=Task F)
  let z := fun i => saved (x i).1
  have q : Paid F x z U := (v.fst.paid x u).seq
    ((paid_saved _ (fun i => (a i).yPos)).mono (fun i => (a i).init δ))
  have s := q.seq (paid_support z u (fun i => (a i).cost_mask h (b i)))
  have l := q.seq (paid_left z u (fun i => ((a i).cost_mask h (b i)).2.1))
  have t := v.fst.fst
  exact ((t.fst.pair (fixed_stride.pair t.snd.snd)).paid x u).pair
    (s.pair (l.pair (v.fst.snd.snd.paid x u)))

end NR15.Flag.Assembly
