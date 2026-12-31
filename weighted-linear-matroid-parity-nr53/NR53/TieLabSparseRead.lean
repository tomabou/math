import NR53.TieLabSparsePass

/-! The partner addresses and cumulative gauge take one linear scan, including all reads from both pair rows. -/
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
variable [NeZero n] {c : Display F} {h : Bool} {idx : ℕ}

theorem paid_pairInit (F : Type) [Field F] [DecidableEq F] (x : ι → ℕ × Mem ℕ)
    (b : Budget t) (r : ∀ i, ((x i).1:ℝ) ≤ t i) :
    Paid F x (fun i => pairInit F (x i).1 (x i).2) t := by
  have y := Fixed.var (F:=F) (X:=(ℕ × Mem ℕ) × ℕ)
  exact Fixed.left.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0)))
    ((y.fst.snd.get y.snd).pair ((Fixed.lit 1).pair (.lit 0))) x b r

theorem paid_combine (x : ι → ℕ × Diagonal F × Diagonal F)
    (b : Budget t) (r : ∀ i, ((x i).1:ℝ) ≤ t i) :
    Paid F x (fun i => combine (x i).1 (x i).2.1 (x i).2.2) t := by
  have y := Fixed.var (F:=F) (X:=(ℕ × Diagonal F × Diagonal F) × ℕ)
  have p := y.fst.snd.fst
  have a := p.get y.snd
  have q := (p.get a.fst).snd
  have v := (y.fst.snd.snd.get y.snd).snd
  exact Fixed.left.payTab ((Fixed.num 0).pair ((Fixed.lit 0).pair (.lit 0)))
    (a.fst.pair (((v.fst.mul a.snd.fst).add (v.snd.mul q.snd)).pair
      ((v.fst.mul a.snd.snd).add (v.snd.mul q.fst)))) x b r

end

/-! The launch array uses a distinguished source row at address zero. Both the row vector and the rectangular grid are explicitly materialized. -/
section

def grid (c : Display F) :=
  rectangle (c.1.2+1) (c.1.1+1) fun i j =>
    if decide (i = 0) then c.2.2 (j-1) else c.2.1 (i-1) (j-1)

def source (c : Display F) := tab 0 c.1.1 c.2.2

variable {c : Display F}

theorem Displays.depicts (v : Displays a K x c) : Uncut.Depicts a K x (grid c) := by
  constructor
  · intro i
    rw [grid,v.size,rectangle_in _ (Nat.succ_pos _) (Nat.succ_lt_succ i.isLt)]
    simpa using v.source i
  intro i j h
  rw [grid,v.size,rectangle_in _ (Nat.succ_lt_succ h) (Nat.succ_lt_succ j.isLt)]
  simpa using v.row i j h

theorem Displays.padded (v : Displays a K x c) : Sparse.source c = padAxes x 0 := by
  rw [Sparse.source,v.size,pad_tab,show (fun i : Fin n => c.2.2 i.val) = x from funext v.source]

theorem paid_grid (x : ι → Display F) :
    Paid F x (fun i => (grid (x i),source (x i)))
      (fun i => areaCost (x i).1.1 (x i).1.2) := by
  let T := fun i => areaCost (x i).1.1 (x i).1.2
  have b : Budget T := fun _ => (area_room _ _).1
  have y := Fixed.var (F:=F) (X:=Display F)
  have t := Fixed.var (F:=F) (X:=Display F × ℕ)
  have z := Fixed.var (F:=F) (X:=(Display F × ℕ) × ℕ)
  have v := z.fst.fst.snd
  have j := z.snd.dec (.num 1)
  have q := (z.fst.snd.eq (.num 0)).branch (v.snd.get j)
    ((v.fst.get (z.fst.snd.dec (.num 1))).get j)
  have c := (y.fst.snd.inc (.num 1)).payRect (y.fst.fst.inc (.num 1)) q x b
    (fun i => by
      simp only [T,areaCost,Nat.cast_add,Nat.cast_one]
      exact ⟨le_mul_of_one_le_left (by positivity) (by simp),
        le_mul_of_one_le_right (by positivity) (by simp),(mul_comm _ _).le⟩)
  exact c.pair (y.fst.fst.payTab (.lit 0) (t.fst.snd.snd.get t.snd) x b
    (fun _ => (area_room _ _).2.1))

end

/-! At any cut point the numerical prefix cache contains the correct representative and price of every old coordinate. -/
section
variable [NeZero n] {c : Display F} {h : Bool} {idx : ℕ}

section

abbrev Handle (F : Type) := Fast.Cache F × ℕ

def handle (y : Refill.File F) (vs : Fast.Ranges) (k : ℕ) : Handle F :=
  (Fast.cache y vs,k)

namespace Handle
variable (r : Handle F)

abbrev file := r.1.1.1.1
abbrev spans := r.1.1.1.2
abbrev totals := r.1.1.2
abbrev index := r.2
def lo := cut r.spans.1 r.index
def hi := cut r.spans.1 (r.index+1)
def pin := Fast.peak r.file (tip r.spans.1 r.index)
def group (i : ℕ) := (r.1.2 (r.index+1) i).1.1
def quote := (r.1.2 r.index r.pin).1.2
def length := Fast.amount r.totals r.lo r.hi

end Handle

namespace Listed
variable (g₀ : Listed n a y vs)
include g₀

theorem address (e : k < vs.1.1) :
    (handle y vs k).pin = (pivotAt n y vs k).val :=
  g₀.pivot _ (g₀.good.partition.room e)

theorem cell_owner (h : ∀ i, y.root i.val = (root i).val)
    (e : o ≤ y.count) (i : Fin n) :
    (y.cell i.val o).1 = (Old.owner root y.tape o i).val := by
  induction o with
  | zero => exact h i
  | succ o ih =>
    have t : (y.flags o).2.2.2.2 i.val = true ↔ i ∈ Old.area n y.tape o := Iff.rfl
    change (y.write i.val o (y.cell i.val o)).1 = _
    rw [Refill.File.write,Old.owner_next]
    by_cases b : (y.flags o).2.2.2.2 i.val = true
    · rw [ite_eq_left b,ite_eq_left (t.mp b)]
      exact g₀.pivot _ e
    rw [ite_eq_right b,ite_eq_right (mt t.mpr b)]
    exact ih (Nat.le_of_succ_le e)

theorem label (h : ∀ i, y.root i.val = (root i).val) (e : k < vs.1.1)
    (i : Fin n) :
    (handle y vs k).group i.val =
      (Old.owner root y.tape (cut vs.1 k+blockSize vs.1 k) i).val := by
  change (Fast.sample y vs (k+1) i.val).1.1 = _
  rw [g₀.good.sample_at (i.isLt.trans_eq g₀.width.symm) e,g₀.endAt e]
  exact g₀.cell_owner h (g₀.good.partition.upper e) i

theorem quote (e : k < vs.1.1) :
    (handle y vs k).quote = y.price n (cut vs.1 k) (pivotAt n y vs k) := by
  change (Fast.sample y vs k (handle y vs k).pin).1.2 = _
  rw [g₀.address e,g₀.good.sample_at ((pivotAt n y vs k).isLt.trans_eq g₀.width.symm) e.le]
  rfl

end Listed

end

/-! The signed charge and unsigned block length come from different components of the saved pair. The old contact matrix is reconstructed by inverse congruence. -/
theorem limit_amount (root : Fin n → Fin n) (H : Form F (Fin n → F)) (l : o+b ≤ y.count) :
    Fast.amount (Fast.totals y) o (o+b) = (Old.route root y H).limit o b := by
  let u := Old.route root y H
  apply Int.ofNat_injective
  change (Fast.amount (Fast.totals y) o (o+b) : ℤ) = ((Old.route root y H).limit o b : ℤ)
  rw [Route.limit_eq]
  induction b with
  | zero => simp [Fast.amount]
  | succ b ih =>
    rw [Nat.add_succ,Fast.plus_amount (Nat.le_add_right _ _) l,Int.natCast_add,
      ih (by omega),Route.now_next]
    rfl

theorem Listed.elapsed (g₀ : Listed n a y vs) (e : k < vs.1.1) (root : Fin n → Fin n)
    (H : Form F (Fin n → F)) :
    (handle y vs k).length =
      (Old.route root y H).limit (cut vs.1 k) (blockSize vs.1 k) := by
  change Fast.amount (Fast.totals y) (cut vs.1 k) (cut vs.1 (k+1)) = _
  rw [← g₀.endAt e]
  exact limit_amount root H (by rw [g₀.endAt e];exact g₀.good.partition.upper e)

theorem first_zone (h : Segment u color o b s) (i : Fin n) :
    0 < u.delay o b i ↔ i ∉ u.zone o := by
  have z : i ∈ u.zone o ↔ u.first o b i ≤ 0 := h.in_zone h.positive
  rw [Route.delay,z,not_le]
  constructor
  · intro l
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,Route.now_zero] at l
    omega
  intro l
  simpa only [Route.now_zero] using h.strict l (u.first_bound _ _ _)

theorem dual_shift (D : Matrix (Fin n) (Fin n) F) :
    dual (Matrix.toLin' Dᵀ) = D := by
  simp [dual]

theorem at_cut (g₀ : Listed n a y vs) (h : Schedule (Old.route root y H)
    color y.count vs.1) (e : k ≤ vs.1.1) :
    transport (blade n y vs k)⁻¹ (physical H) = (Old.route root y H).contact (cut vs.1 k) := by
  obtain ⟨D,a,t,b⟩ := Old.accumulated
    (fun i hi => h.rows i (hi.trans_le (g₀.good.partition.upper e))) rfl
  have z : blade n y vs k = D := (congrArg dual t).trans (dual_shift D)
  have s : transport D ((Old.route root y H).contact (cut vs.1 k)) = physical H := b
  rw [z,← s,transport_comp,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp a),
    transport_one]

/-! Masked contacts and the two columns of the old correction from the saved index. Testing membership at the first row suffices to detect a positive delay. -/
section

namespace Handle
variable (r : Handle F)

def columnAt (i : ℕ) :=
  (if decide (i = r.pin) then 1 else 0) + atBlock r.file r.spans r.index i

def raw (c : Display F) (i j : ℕ) :=
  if decide (r.group i = r.group j) then point c i j else 0

def late (c : Display F) (j : ℕ) :=
  if (r.file.flags r.lo).2.2.2.2 j then 0 else r.raw c r.pin j

def matrixAt (c : Display F) (i j : ℕ) :=
  r.raw c i j - (r.columnAt i * r.late c j - r.late c i * r.columnAt j)

def corrected (c : Display F) : Display F :=
  (c.1,rectangle c.1.2 c.1.1 (r.matrixAt c),tab 0 c.1.1 r.columnAt)

end Handle

structure Focus (a : ℕ) (y : Refill.File F) (vs : Fast.Ranges) (k : ℕ)
    (root : Fin n → Fin n) (H : Form F (Fin n → F)) : Prop where
  listed : Listed n a y vs
  labels : ∀ i, y.root i.val = (root i).val
  run : Schedule (Old.route root y H) (rowBits n a) y.count vs.1
  index : k < vs.1.1

def restricted (u : Route F n Y) (o b : ℕ) :=
  onChildren (u.owner (o+b)) (u.contact o)

def origin (u : Route F n Y) (o b : ℕ) (s : Fin n) := center s (u.columns o b)
def corrected (u : Route F n Y) (o b : ℕ) (s : Fin n) :=
  adjusted s (u.delay o b) (restricted u o b) (u.columns o b)

namespace Focus
variable (j₀ : Focus a y vs k root H)
local notation "u₀" => Old.route root y H
local notation "o₀" => cut (Prod.fst vs) k
local notation "b₀" => blockSize (Prod.fst vs) k
local notation "s₀" => pivotAt n y vs k
include j₀

theorem column (i : Fin n) :
    (handle y vs k).columnAt i.val = origin u₀ o₀ b₀ s₀ i := by
  change (if decide (i.val = (handle y vs k).pin) then 1 else 0) +
    atBlock y vs k i.val = _
  rw [j₀.listed.address j₀.index,j₀.listed.at_block j₀.index,column_sum root y vs H]
  simp [origin,center,Pi.single_apply,Fin.val_inj]

theorem raw (t : Displays a ((u₀).contact o₀) x c) (i j : Fin n) :
    (handle y vs k).raw c i.val j.val = restricted u₀ o₀ b₀ i j := by
  rw [Handle.raw,t.point_at,j₀.listed.label j₀.labels j₀.index,
    j₀.listed.label j₀.labels j₀.index]
  simp only [decide_eq_true_eq,Fin.val_inj,restricted,onChildren,Matrix.of_apply]
  split_ifs
  · rfl
  · rename_i h e
    exact (e h).elim
  · rename_i h e
    exact (h e).elim
  rfl

theorem late (t : Displays a ((u₀).contact o₀) x c) (j : Fin n) :
    (handle y vs k).late c j.val = lateRow s₀ ((u₀).delay o₀ b₀) (restricted u₀ o₀ b₀) j := by
  rw [Handle.late,j₀.listed.address j₀.index,j₀.raw t,lateRow]
  have x : ((handle y vs k).file.flags (handle y vs k).lo).2.2.2.2 j.val = true ↔
      j ∈ (u₀).zone o₀ := Iff.rfl
  simp only [x,first_zone (j₀.run.interval j₀.index),ite_not]

theorem display (t : Displays a ((u₀).contact o₀) x c) :
    Displays a (corrected u₀ o₀ b₀ s₀) (origin u₀ o₀ b₀ s₀) ((handle y vs k).corrected c) := by
  have w := (j₀.run.interval j₀.index).formation.joined
  refine ⟨t.size,w.active,w.cross,?_,?_⟩
  · intro i j l
    simp only [Handle.corrected,t.size,rectangle_in _ l j.isLt,Handle.matrixAt,j₀.raw t,
      j₀.column,j₀.late t]
    rfl
  intro i
  simp only [Handle.corrected,t.size,tab_in _ _ i.isLt,j₀.column]

end Focus

end

end

/-! All scalar reads needed for the correction have constant cost. Only the supplied directory is consulted. -/
section
variable {A : Type} {q₀ : A → Handle F} {c : A → Display F} {i₀ j₀ : A → ℕ}

theorem fix_lo (e : Fixed F q₀) : Fixed F (fun a => (q₀ a).lo) :=
  (e.fst.fst.fst.snd.fst.snd.get e.snd).snd

theorem fix_hi (e : Fixed F q₀) : Fixed F (fun a => (q₀ a).hi) :=
  (e.fst.fst.fst.snd.fst.snd.get (e.snd.inc (.num 1))).snd

theorem fix_pin (e : Fixed F q₀) : Fixed F (fun a => (q₀ a).pin) :=
  Fast.fixed_peak e.fst.fst.fst.fst (fixed_tip e.fst.fst.fst.snd.fst e.snd)

theorem fix_clock (e : Fixed F q₀) :
    Fixed F (fun a => ((q₀ a).quote,(q₀ a).length)) := by
  have v := e.fst.fst.snd
  have p := ((e.fst.snd.get e.snd).get (fix_pin e)).fst.snd
  exact p.pair ((v.get (fix_hi e)).snd.dec (v.get (fix_lo e)).snd)

theorem fix_group (e : Fixed F q₀) (i : Fixed F i₀) :
    Fixed F (fun a => (q₀ a).group (i₀ a)) :=
  ((e.fst.snd.get (e.snd.inc (.num 1))).get i).fst.fst

theorem fix_column (e : Fixed F q₀) (i : Fixed F i₀) :
    Fixed F (fun a => (q₀ a).columnAt (i₀ a)) := by
  have v := e.fst.fst.fst
  exact ((i.eq (fix_pin e)).branch (.lit 1) (.lit 0)).add (fix_atBlock v.fst v.snd e.snd i)

theorem fix_raw (e : Fixed F q₀) (x : Fixed F c) (i : Fixed F i₀) (j : Fixed F j₀) :
    Fixed F (fun a => (q₀ a).raw (c a) (i₀ a) (j₀ a)) :=
  ((fix_group e i).eq (fix_group e j)).branch (fixed_point x i j) (.lit 0)

theorem fix_late (e : Fixed F q₀) (x : Fixed F c) (i : Fixed F i₀) :
    Fixed F (fun a => (q₀ a).late (c a) (i₀ a)) := by
  have w := e.fst.fst.fst.fst
  have g := ((w.fst.fst.snd.snd.snd.fst.snd.get (fix_lo e)).snd.snd.snd.snd.get i)
  exact g.branch (.lit 0) (fix_raw e x (fix_pin e) i)

theorem fix_matrix (e : Fixed F q₀) (x : Fixed F c) (i : Fixed F i₀) (j : Fixed F j₀) :
    Fixed F (fun a => (q₀ a).matrixAt (c a) (i₀ a) (j₀ a)) :=
  (fix_raw e x i j).sub (((fix_column e i).mul (fix_late e x j)).sub
    ((fix_late e x i).mul (fix_column e j)))

theorem pay_correction (X : ι → Handle F × Display F) :
    Paid F X (fun i => (X i).1.corrected (X i).2)
      (fun i => areaCost (X i).2.1.1 (X i).2.1.2) := by
  let T := fun i => areaCost (X i).2.1.1 (X i).2.1.2
  have b : Budget T := fun _ => (area_room _ _).1
  have x := Fixed.var (F:=F) (X:=Handle F × Display F)
  have y := Fixed.var (F:=F) (X:=(Handle F × Display F) × ℕ)
  have z := Fixed.var (F:=F) (X:=((Handle F × Display F) × ℕ) × ℕ)
  have u := x.snd.fst
  have h := u.snd.payRect u.fst (fix_matrix z.fst.fst.fst z.fst.fst.snd z.fst.snd z.snd) X b
    (fun _ => ⟨(area_room _ _).2.2.1,(area_room _ _).2.1,(area_room _ _).2.2.2⟩)
  exact (u.paid X b).pair (h.pair (u.fst.payTab (.lit 0)
    (fix_column y.fst.fst y.snd) X b (fun _ => (area_room _ _).2.1)))

end

end NR53.Repair.Actual.Sparse
