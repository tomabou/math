import NR53.TieLabObserveStart

/-! A row rectangle and a single vector. Arbitrary unmasked contacts are read by two scalar tests and at most one array lookup. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Sparse
open Matrix Finset Skew Wedge Phys Front Classical
variable {F Y : Type} [Field F] {n : ℕ} {i j s : Fin n}
  {o b k m : ℕ} {K C D J : Matrix (Fin n) (Fin n) F}
  {W M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {color : Fin n → Bool} {v x : Fin n → F} {P d : Fin n → ℤ}
variable {u : Route F n Y}
open Wedge.Spin Phys.Reader Branched Phys.Reader.Collect.ByOwner
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ} [DecidableEq F]
  {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {z : Cabinet F} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r : Bool} {root : Fin n → Fin n}
variable {y : Refill.File F} {L : Set (Fin n)} {l : ℤ}
  {H₀ : Form F (Fin n → F)} {labels : Mem ℕ} {fees : Mem ℤ}
open Old
variable {B E A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {A H : Form F (Fin n → F)} {T₁ : FamilyOut F (Fin n)} {q : Fin n → ℤ}
  {Z : List (Fin n)} {ρ : Wedge.Spin.Session F (Fin n)}
open Wedge.Spin.Fold Branched.Reduce
variable {xs ys : List (Slip F (Fin n))} {z₀ : Reduce.Peel.State F}
  {γ : Spin.Structure (Fin n)} {μ : Fin n → Fin n} {b₀ : Slip F (Fin n)} {l₀ : X}
  {G : Matrix (Fin n) (Fin n) F} {mp : Mem (ℕ × F × F)} {g : Fin n → Y}
open Postorder.Split Contacts.Remap.Runs
variable {cuts : Postorder.Split.Table} {init π' p' : Fin n → ℤ} {κ' : Replace.Packet F}
  {G' : Matrix (Fin n) (Fin n) F} {fees' : Mem ℤ}
open Gauge Retie Observed Branched.Refill
variable {ι : Type*} {t : ι → ℝ} {n₀ a₀ : ι → ℕ}
  {vs : Fast.Ranges} {f : Fin n → F × F} {w : Mem F} {δ : ℝ}

section

abbrev Display (F : Type) := (ℕ × ℕ) × Grid F × Mem F
abbrev Diagonal (F : Type) := Mem (ℕ × F × F)

def point (c : Display F) (i j : ℕ) :=
  if decide (i < c.1.2) then c.2.1 i j
  else if decide (j < c.1.2) then 0 - c.2.1 j i else 0

structure Displays (a : ℕ) (K : Matrix (Fin n) (Fin n) F) (x : Fin n → F)
    (c : Display F) : Prop where
  size : c.1 = (n,a)
  alt : Alt K
  cross : Old.Colored K (rowBits n a)
  row : ∀ i j : Fin n, i.val < a → c.2.1 i.val j.val = K i j
  source : ∀ i : Fin n, c.2.2 i.val = x i

variable {c : Display F}

theorem Displays.point_at (v : Displays a K x c) (i j : Fin n) :
    point c i.val j.val = K i j := by
  rw [point,v.size]
  simp only [decide_eq_true_eq,zero_sub]
  split
  next t => exact v.row i j t
  split
  next t =>
    rw [v.row j i t]
    exact (congrArg (fun M : Matrix (Fin n) (Fin n) F => M j i) v.alt.transpose).symm
  next l h =>
    by_contra e
    exact v.cross i j (Ne.symm e) (by simp [rowBits,l,h])

theorem paint (p : Preserves D color color) (c : Old.Colored K color) :
    Old.Colored (transport D K) color := by
  intro i j y
  obtain ⟨u,w,e,f,m⟩ := transport_trace y
  rw [p i u e,p j w f]
  exact c u w m

def areaCost (n a : ℕ) := ((n:ℝ)+1)*((a:ℝ)+1)
theorem area_room (n a : ℕ) :
    1 ≤ areaCost n a ∧ (n:ℝ) ≤ areaCost n a ∧ (a:ℝ) ≤ areaCost n a ∧
    (a:ℝ)*n ≤ areaCost n a := by
  unfold areaCost
  constructor
  · exact one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  constructor
  · exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_right (by positivity) (by simp))
  constructor
  · exact (le_add_of_nonneg_right zero_le_one).trans
      (le_mul_of_one_le_left (by positivity) (by simp))
  rw [mul_comm]
  gcongr <;> simp

end

/-! The same elementary routine handles a pivot shear and a change of leaf coordinates. Each row has at most two prescribed coefficients. -/
section
variable {c : Display F}

def expand (u : Diagonal F) (v : Mem F) (i : ℕ) :=
  (u i).2.1 * v i + (u i).2.2 * v (u i).1

def cell (u : Diagonal F) (c : Display F) (i j : ℕ) :=
  (u i).2.1 * ((u j).2.1 * point c i j + (u j).2.2 * point c i (u j).1) +
  (u i).2.2 * ((u j).2.1 * point c (u i).1 j + (u j).2.2 * point c (u i).1 (u j).1)

def shift (u : Diagonal F) (c : Display F) : Display F :=
  (c.1,rectangle c.1.2 c.1.1 (cell u c),tab 0 c.1.1 (expand u c.2.2))

def Holds (u : Diagonal F) (μ : Fin n → Fin n) (f : Fin n → F × F) :=
  ∀ i : Fin n, u i.val = ((μ i).val,f i)

theorem action (f : Fin n → F × F) (μ : Fin n → Fin n) (x : Fin n → F) (i : Fin n) :
    (byPair μ f *ᵥ x) i = (f i).1 * x i + (f i).2 * x (μ i) := by
  change ((f i).1 • axis F i + (f i).2 • axis F (μ i)) ⬝ᵥ x = _
  simp only [add_dotProduct,smul_dotProduct,smul_eq_mul,axis,single_dotProduct,one_mul]

theorem congruence (f : Fin n → F × F) (μ : Fin n → Fin n)
    (K : Matrix (Fin n) (Fin n) F) (i j : Fin n) :
    transport (byPair μ f) K i j =
      (f i).1 * ((f j).1 * K i j + (f j).2 * K i (μ j)) +
      (f i).2 * ((f j).1 * K (μ i) j + (f j).2 * K (μ i) (μ j)) := by
  have e (k : Fin n) : (K * (byPair μ f)ᵀ) k j =
      (f j).1 * K k j + (f j).2 * K k (μ j) := by
    change K k ⬝ᵥ byPair μ f j = _
    rw [dotProduct_comm]
    exact action f μ (K k) j
  rw [transport,Matrix.mul_assoc]
  change (byPair μ f *ᵥ (fun l => (K * (byPair μ f)ᵀ) l j)) i = _
  rw [action,e,e]

theorem Displays.shifted (v : Displays a K x c) {u : Diagonal F} (h : Holds u μ f)
    (e : Preserves (byPair μ f) (rowBits n a) (rowBits n a)) :
    Displays a (transport (byPair μ f) K) (byPair μ f *ᵥ x) (shift u c) := by
  refine ⟨v.size,transport_alt _ v.alt,paint e v.cross,?_,?_⟩
  · intro i j l
    simp only [shift,v.size,rectangle_in _ l j.isLt,cell,h _,v.point_at,congruence]
  intro i
  simp only [shift,v.size,tab_in _ _ i.isLt,expand,h _,v.source,action]

end

/-! One sparse congruence costs a constant number of scalar operations per stored entry. -/
section
variable {Z : Type} {b : Z → Display F} {d : Z → Diagonal F} {m r : Z → ℕ}

theorem fixed_point (x : Fixed F b) (i : Fixed F m) (j : Fixed F r) :
    Fixed F (fun z => point (b z) (m z) (r z)) := by
  have h := x.fst.snd
  have c := x.snd.fst
  exact (i.lt h).branch ((c.get i).get j)
    ((j.lt h).branch ((Fixed.lit 0).sub ((c.get j).get i)) (.lit 0))

theorem fixed_cell (u : Fixed F d) (x : Fixed F b) (i : Fixed F m) (j : Fixed F r) :
    Fixed F (fun z => cell (d z) (b z) (m z) (r z)) := by
  have s := u.get i
  have w := u.get j
  have a := (w.snd.fst.mul (fixed_point x i j)).add (w.snd.snd.mul (fixed_point x i w.fst))
  have l := (w.snd.fst.mul (fixed_point x s.fst j)).add
    (w.snd.snd.mul (fixed_point x s.fst w.fst))
  exact (s.snd.fst.mul a).add (s.snd.snd.mul l)

theorem fixed_expand (u : Fixed F d) {y : Z → Mem F} (x : Fixed F y) (i : Fixed F m) :
    Fixed F (fun z => expand (d z) (y z) (m z)) := by
  have s := u.get i
  exact (s.snd.fst.mul (x.get i)).add (s.snd.snd.mul (x.get s.fst))

theorem pay_shift (X : ι → Diagonal F × Display F) :
    Paid F X (fun i => shift (X i).1 (X i).2)
      (fun i => areaCost (X i).2.1.1 (X i).2.1.2) := by
  let T := fun i => areaCost (X i).2.1.1 (X i).2.1.2
  have b : Budget T := fun _ => (area_room _ _).1
  have x := Fixed.var (F:=F) (X:=Diagonal F × Display F)
  have y := Fixed.var (F:=F) (X:=(Diagonal F × Display F) × ℕ)
  have z := Fixed.var (F:=F) (X:=((Diagonal F × Display F) × ℕ) × ℕ)
  have u := x.snd.fst
  have h := u.snd.payRect u.fst (fixed_cell z.fst.fst.fst z.fst.fst.snd z.fst.snd z.snd)
    X b (fun i => ⟨(area_room _ _).2.2.1,(area_room _ _).2.1,(area_room _ _).2.2.2⟩)
  exact (u.paid X b).pair (h.pair (u.fst.payTab (.lit 0)
    (fixed_expand y.fst.fst y.fst.snd.snd.snd y.snd) X b (fun _ => (area_room _ _).2.1)))

end

/-! Only the directory and the postorder records are required for applying a chain. The hypotheses here follow from the actual saved tape. -/
section
variable [NeZero n] {c : Display F} {h : Bool} {idx : ℕ}

section

structure Listed (n a : ℕ) [NeZero n] (y : Refill.File F) (vs : Fast.Ranges) : Prop where
  width : y.width = n
  good : Fast.Good y vs
  pivot : ∀ o < y.count, Fast.peak y o = (Old.pin n y.tape o).val
  off : ∀ o < y.count, Old.delta n y.tape o (Old.pin n y.tape o) = 0
  support : ∀ o < y.count, ∀ i, Old.delta n y.tape o i ≠ 0 →
    rowBits n a i = rowBits n a (Old.pin n y.tape o)

theorem listed (h : Footprint r y.tape β root π p (tones n a) J C M)
    (w : y.width = n) (e : Fast.Good y vs) : Listed n a y vs := by
  obtain ⟨_,_,_,z,_⟩ := h.saved
  have t (o) (b : o < y.count) := z.taped.colors (Nat.zero_le o)
    (by rw [zero_add,← h.size];exact b)
  have r (o) (b : o < y.count) : Fast.peak y o = (Old.pin n y.tape o).val := by
    obtain ⟨i,_,e,_,_⟩ := t o b
    change (y.tape.2.1.2 o).1 = i.val at e
    change (y.tape.2.1.2 o).1 = _
    simp [Old.pin,e,i.isLt]
  refine ⟨w,e,r,?_,?_⟩
  · intro o b
    obtain ⟨i,_,e,f,_⟩ := t o b
    have d : Old.pin n y.tape o = i := Fin.ext ((r _ b).symm.trans e)
    rw [Old.delta,d]
    exact column_off f
  intro o b i u
  obtain ⟨j,_,e,f,w⟩ := t o b
  have d : Old.pin n y.tape o = j := Fin.ext ((r _ b).symm.trans e)
  rw [Old.delta,d] at u
  have t := (w i (column_active u f)).2
  change Branched.signs (rowBits n a) j = Branched.signs (rowBits n a) i at t
  rw [d]
  cases e₁ : rowBits n a i <;> cases e₂ : rowBits n a j <;> simp_all [Branched.signs]

namespace Listed
variable (h₀ : Listed n a y vs)
include h₀

theorem value (b : o < y.count) (i : Fin n) :
    Fast.delta y o i.val = Old.delta n y.tape o i := by
  have u : (orderTag n y.tape).col o i = y.vectors o i.val :=
    rectangle_in y.vectors b i.isLt
  rw [Old.delta,offset,u,Fast.delta,h₀.pivot _ b]
  simp [axis,Pi.single_apply,Fin.val_inj,eq_comm]

theorem pin (e : k < vs.1.1) (lo : cut vs.1 k ≤ o) (hi : o < cut vs.1 (k+1)) :
    Old.pin n y.tape o = Old.pin n y.tape (tip vs.1 k) := by
  apply Fin.ext
  rw [← h₀.pivot _ (hi.trans_le (h₀.good.partition.upper e)),
    ← h₀.pivot _ (h₀.good.partition.room e)]
  exact h₀.good.partition.same _ e _ lo hi

end Listed

end

/-! Each axis has at most one nonzero increment in a block. Read that position once and recover the exact summed shear. -/
section

def atBlock (y : Refill.File F) (vs : Fast.Ranges) (k i : ℕ) :=
  let p := vs.2.2 k i
  if p < cut vs.1 k then 0 else
  if p < cut vs.1 (k+1) then Fast.delta y p i else 0

def accumulated (n : ℕ) [NeZero n] (y : Refill.File F) (o b : ℕ) :=
  fun i => ∑ h ∈ range b, Old.delta n y.tape (o+h) i

def column (n : ℕ) [NeZero n] (y : Refill.File F) (vs : Fast.Ranges) (k : ℕ) :=
  accumulated n y (cut vs.1 k) (blockSize vs.1 k)

theorem column_sum (root : Fin n → Fin n) (y : Refill.File F) (vs : Fast.Ranges)
    (H : Form F (Fin n → F)) (k : ℕ) :
    column n y vs k = summed ((Old.route root y H).columns (cut vs.1 k) (blockSize vs.1 k)) := by
  funext i
  exact (Fin.sum_univ_eq_sum_range (fun h => Old.delta n y.tape (cut vs.1 k+h) i)
    (blockSize vs.1 k)).symm

namespace Listed
variable (g₀ : Listed n a y vs) (e : k < vs.1.1)
include g₀ e

theorem endAt : cut vs.1 k + blockSize vs.1 k = cut vs.1 (k+1) :=
  Nat.add_sub_of_le (g₀.good.partition.step k e).le

theorem occurs (i : Fin n) (l : m < blockSize vs.1 k)
    (b : Old.delta n y.tape (cut vs.1 k+m) i ≠ 0) :
    vs.2.2 k i.val = cut vs.1 k+m := by
  have h := g₀.endAt e
  have v : cut vs.1 k+m < cut vs.1 (k+1) := by omega
  have a : i.val < y.width := i.isLt.trans_eq g₀.width.symm
  exact g₀.good.hit k e _ (Nat.le_add_right _ _) v i.val a
    (by rw [g₀.value (v.trans_le (g₀.good.partition.upper e))];exact b)

theorem at_block (i : Fin n) : atBlock y vs k i.val = column n y vs k i := by
  let p := vs.2.2 k i.val
  let o := cut vs.1 k
  have t := g₀.endAt e
  unfold atBlock column accumulated
  dsimp only
  split
  next l =>
    symm
    refine sum_eq_zero fun m h => ?_
    by_contra b
    have := g₀.occurs e i (mem_range.mp h) b
    omega
  next l =>
    split
    next u =>
      have h : p-o < blockSize vs.1 k := by unfold p o;omega
      rw [sum_eq_single_of_mem (p-o) (mem_range.mpr h)]
      · have d : cut vs.1 k + (p-o) = p := Nat.add_sub_of_le (le_of_not_gt l)
        rw [d]
        exact g₀.value (u.trans_le (g₀.good.partition.upper e)) i
      intro m v d
      by_contra b
      have := g₀.occurs e i (mem_range.mp v) b
      unfold p o at d;omega
    next u =>
      symm
      refine sum_eq_zero fun m h => ?_
      by_contra b
      have q := mem_range.mp h
      have := g₀.occurs e i q b
      omega

end Listed

end

/-! All elementary updates with the same pivot compose to one shear. Their dual product is taken in the opposite order from the primal basis changes. -/
section

def pivotAt (n : ℕ) [NeZero n] (y : Refill.File F) (vs : Fast.Ranges) (k : ℕ) :=
  Old.pin n y.tape (tip vs.1 k)

def operator (n : ℕ) [NeZero n] (y : Refill.File F) (vs : Fast.Ranges) (k : ℕ) :=
  changeAt (pivotAt n y vs k) (column n y vs k)

def blade (n : ℕ) [NeZero n] (y : Refill.File F) (vs : Fast.Ranges) (k : ℕ) :=
  Retie.dual (Old.basis n y.tape (cut vs.1 k))

namespace Listed
variable (g₀ : Listed n a y vs) (e : k < vs.1.1)
include g₀

theorem start : blade n y vs 0 = 1 := by
  rw [blade,g₀.good.partition.zero]
  change Retie.dual (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)) = 1
  simp [Retie.dual]

include e

theorem around (h : m < blockSize vs.1 k) :
    Old.pin n y.tape (cut vs.1 k+m) = pivotAt n y vs k ∧
    cut vs.1 k+m < y.count := by
  have := g₀.endAt e
  have v : cut vs.1 k + m < cut vs.1 (k+1) := by omega
  exact ⟨g₀.pin e (Nat.le_add_right _ _) v,v.trans_le (g₀.good.partition.upper e)⟩

theorem clear : column n y vs k (pivotAt n y vs k) = 0 := by
  unfold column accumulated
  apply sum_eq_zero
  intro m h
  obtain ⟨r,l⟩ := g₀.around e (mem_range.mp h)
  rw [← r]
  exact g₀.off _ l

theorem side (i : Fin n) (h : column n y vs k i ≠ 0) :
    rowBits n a i = rowBits n a (pivotAt n y vs k) := by
  by_contra u
  apply h
  unfold column accumulated
  refine sum_eq_zero fun m b => ?_
  obtain ⟨r,l⟩ := g₀.around e (mem_range.mp b)
  by_contra v
  exact u ((g₀.support _ l i v).trans (congrArg _ r))

theorem prefix_basis (h : m ≤ blockSize vs.1 k) :
    Retie.dual (Old.basis n y.tape (cut vs.1 k+m)) =
      blade n y vs k * changeAt (pivotAt n y vs k) (accumulated n y (cut vs.1 k) m) := by
  induction m with
  | zero =>
    rw [show accumulated n y (cut vs.1 k) 0 = 0 by ext; simp [accumulated],
      change_zero,Matrix.mul_one]
    rfl
  | succ m ih =>
    have d : accumulated n y (cut vs.1 k) (m+1) = accumulated n y (cut vs.1 k) m +
        Old.delta n y.tape (cut vs.1 k+m) := by
      funext i
      rw [accumulated,Finset.sum_range_succ]
      rfl
    obtain ⟨x,l⟩ := g₀.around e h
    rw [Nat.add_succ]
    change Retie.dual ((Old.advance n y.tape (cut vs.1 k+m)).comp
      (Old.basis n y.tape (cut vs.1 k+m))) = _
    rw [Gauge.dual_comp,ih (Nat.le_of_succ_le h),Old.advance,Old.delta,Old.shear_eq,
      Gauge.dual_change,x,d,Matrix.mul_assoc]
    rw [← x,← Old.delta,change_comp _ _ (g₀.off _ l)]

theorem next : blade n y vs (k+1) = blade n y vs k * operator n y vs k := by
  have t := g₀.prefix_basis e (le_refl _)
  rw [g₀.endAt e] at t
  exact t

end Listed

end

end

end NR53.Repair.Actual.Sparse
