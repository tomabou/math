import NR53.TieLabMidTrialMoves
import NR53.TieLabSparseOperator
import NR53.PageSparseBare

/-! Identify the original vector slots and zero diagonal on each actual postorder. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Transit
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
open Wedge.Spin Phys.Reader Phys.Reader.Collect.ByOwner Branched
open Postorder Postorder.Split Contacts.Remap NR53.Repair.Actual.Forest
variable {F : Type} [Field F] [DecidableEq F] {n k o m b R t q : ℕ}
  {κ κ' : Replace.Packet F} {cuts : Postorder.Split.Table} {pos labels : Mem ℕ}
  {β : Spin.Structure (Fin n)} {P π σ : Fin n → ℤ}
  {Y : FamilyOut F (Fin n)} {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K C G D : Matrix (Fin n) (Fin n) F} {i j : Fin n}
  {x y : Fin n → F} {f g : Grid F} {op : Sparse.Diagonal F}
  {ι : Type*} {δ : ℝ} {T : ι → ℝ} {h : Bool}

section
variable [NeZero n]

structure Sane (n : ℕ) [NeZero n] (κ : Replace.Packet F) : Prop where
  address : ∀ o < κ.1, (κ.2.1.2 o).1 = (Old.pin n κ o).val
  zero : ∀ o < κ.1, Old.delta n κ o (Old.pin n κ o) = 0

theorem sane (z : Taped (orderTag n κ).Known h 0 β π P σ Y B)
    (m : κ.1 = β.nodes) : Sane n κ := by
  have v (o) (b : o < κ.1) := z.colors (Nat.zero_le o)
    (by rw [zero_add,← m];exact b)
  have r (o) (b : o < κ.1) : (κ.2.1.2 o).1 = (Old.pin n κ o).val := by
    obtain ⟨i,_,e,_,_⟩ := v o b
    change (κ.2.1.2 o).1 = i.val at e
    simp [Old.pin,e,i.isLt]
  refine ⟨r,?_⟩
  intro o b
  obtain ⟨i,_,e,f,_⟩ := v o b
  have d : Old.pin n κ o = i := Fin.ext ((r _ b).symm.trans e)
  rw [Old.delta,d]
  exact Old.column_off f

theorem Sane.raw (u : Sane n κ) (b : o < κ.1) (e : i.val ≠ (κ.2.1.2 o).1) :
    Old.delta n κ o i = κ.2.2 o i.val := by
  rw [u.address _ b] at e
  have r : i ≠ Old.pin n κ o := fun q => e (congrArg Fin.val q)
  have v : (orderTag n κ).col o i = κ.2.2 o i.val := rectangle_in _ b i.isLt
  rw [Old.delta,Wedge.offset,v]
  simp [axis,Ne.symm r]

def bases (n : ℕ) [NeZero n] (κ : Replace.Packet F) (m : ℕ) :=
  Retie.dual (Old.basis n κ m)

def rolls (n : ℕ) [NeZero n] (κ : Replace.Packet F) (o m : ℕ) :=
  fun i => ∑ l ∈ Finset.range m, Old.delta n κ (o+l) i

/-! Collapse a contiguous interval at one pivot to its sum of coefficients. -/
theorem prefix_eq (u : Sane n κ) (g : o+m ≤ κ.1)
    (v : ∀ l < m, Old.pin n κ (o+l) = j) :
    bases n κ (o+m) = bases n κ o * changeAt j (rolls n κ o m) := by
  induction m with
  | zero =>
    rw [show rolls n κ o 0 = 0 by ext; simp [rolls],change_zero,Matrix.mul_one,Nat.add_zero]
  | succ m ih =>
    have d : rolls n κ o (m+1) = rolls n κ o m + Old.delta n κ (o+m) := by
      funext i;rw [rolls,sum_range_succ];rfl
    have x := v _ (Nat.lt_succ_self _)
    have l : o+m < κ.1 := by omega
    rw [Nat.add_succ]
    change Retie.dual ((Old.advance n κ (o+m)).comp (Old.basis n κ (o+m))) = _
    rw [Gauge.dual_comp,← bases,ih l.le (fun i t => v _ (Nat.lt_succ_of_lt t)),Old.advance,
      Old.delta,Old.shear_eq,Gauge.dual_change,x,d,Matrix.mul_assoc]
    rw [← x,← Old.delta,change_comp _ _ (u.zero _ l)]

def pushers (n : ℕ) (cuts : Postorder.Split.Table) (piv : Mem ℕ) (value : Grid F) : Moves F :=
  ((n,cuts.1),tab 0 cuts.1 piv,rectangle cuts.1 n fun k i =>
    if decide (i = piv k) then 0 else value k i)

structure Ranges (n : ℕ) (κ : Replace.Packet F) (cuts : Postorder.Split.Table)
    (piv : Mem ℕ) (value : Grid F) : Prop where
  blocks : Runs.Blocks κ.1 (fun o => (κ.2.1.2 o).1) cuts
  center : ∀ k < cuts.1, piv k = (κ.2.1.2 (Runs.tip cuts k)).1
  gets : ∀ k < cuts.1, ∀ i < n, i ≠ piv k →
    value k i = ∑ m ∈ Finset.range (cut cuts (k+1) - cut cuts k), κ.2.2 (cut cuts k+m) i

end

/-! The compressed pivot instructions implement the dual of the entire recorded basis. -/
section
variable [NeZero n] {piv : Mem ℕ} {val : Grid F}
namespace Ranges
variable (a : Ranges n κ cuts piv val) (u : Sane n κ)

include a u

theorem interval (e : k < cuts.1) (g : m < cut cuts (k+1) - cut cuts k) :
    Old.pin n κ (cut cuts k+m) = Old.pin n κ (Runs.tip cuts k) ∧
    cut cuts k+m < κ.1 ∧ (κ.2.1.2 (cut cuts k+m)).1 = piv k := by
  have t : cut cuts k+m < cut cuts (k+1) := by omega
  have l := t.trans_le (a.blocks.upper (Nat.succ_le_of_lt e))
  have h := a.blocks.same _ e _ (Nat.le_add_right _ m) t
  refine ⟨Fin.ext ?_,l,h.trans (a.center _ e).symm⟩
  rw [← u.address _ l,← u.address _ (a.blocks.room e)]
  exact h

theorem read (e : k < cuts.1) :
    axisRow n (pushers n cuts piv val).2.2 k =
    rolls n κ (cut cuts k) (cut cuts (k+1) - cut cuts k) := by
  funext i
  simp only [axisRow,pushers,rectangle_in _ e i.isLt,rolls]
  split
  next h =>
    have j := of_decide_eq_true h
    symm
    refine sum_eq_zero fun m t => ?_
    obtain ⟨_,r,b⟩ := a.interval u e (mem_range.mp t)
    have f : i = Old.pin n κ (cut cuts k+m) := Fin.ext (j.trans (b.symm.trans (u.address _ r)))
    rw [f]
    exact u.zero _ r
  next h =>
    have j := fun x => h (decide_eq_true x)
    rw [a.gets _ e _ i.isLt j]
    refine (sum_congr rfl ?_).symm
    intro m t
    obtain ⟨_,r,b⟩ := a.interval u e (mem_range.mp t)
    exact u.raw r (b.symm ▸ j)

theorem runs : RunsAs (pushers n cuts piv val) (bases n κ κ.1) := by
  let A := fun k => bases n κ (cut cuts k)
  refine ⟨A,⟨rfl,?_,?_⟩,?_⟩
  · rw [show A 0 = _ from congrArg (bases n κ) a.blocks.zero]
    change Retie.dual (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)) = 1
    simp [Retie.dual]
  · intro k e
    change k < cuts.1 at e
    let i := Old.pin n κ (Runs.tip cuts k)
    have t : piv k = i.val := (a.center _ e).trans (u.address _ (a.blocks.room e))
    refine ⟨i,(tab_in 0 piv e).trans t,?_,?_⟩
    · simp only [axisRow,pushers,rectangle_in _ e i.isLt,ite_eq_left (decide_eq_true t.symm)]
    rw [a.read u e]
    have d := prefix_eq (j:=i) (o:=cut cuts k) (m:=cut cuts (k+1)-cut cuts k)
      u (by rw [Nat.add_sub_of_le (a.blocks.step k e).le];exact a.blocks.upper e)
      (fun m h => (a.interval u e h).1)
    rw [Nat.add_sub_of_le (a.blocks.step k e).le] at d
    exact d
  exact congrArg (bases n κ) a.blocks.last

end Ranges
end

/-! Read the new trial coefficients from the indexed output with one candidate per block and axis. -/
def pinAt (κ : Replace.Packet F) (cuts : Postorder.Split.Table) (k : ℕ) :=
  (κ.2.1.2 (Runs.tip cuts k)).1

def single (n : ℕ) (κ : Replace.Packet F) (cuts : Postorder.Split.Table)
    (pos : Mem ℕ) (k i : ℕ) :=
  let o := pos (k*n+i)
  if decide (o < cut cuts k) then 0 else
    if decide (o < cut cuts (k+1)) then κ.2.2 o i else 0

def future (n : ℕ) (u : Splice.Strip F) :=
  pushers n u.2.1 (pinAt u.1 u.2.1) (single n u.1 u.2.1 u.2.2)

theorem written (a : Splice.Sound n (κ,cuts,pos)) (e : k < cuts.1)
    (l : cut cuts k ≤ o) (r : o < cut cuts (k+1)) (i : ℕ) (w : i < n)
    (m : i ≠ pinAt κ cuts k) (z : κ.2.2 o i ≠ 0) :
    pos (k*n+i) = o := by
  have b : κ.2.1.1 = n := a.width
  rw [← b]
  exact a.tracks _ e _ l r _ (w.trans_eq b.symm)
    (fun y => m (y.trans (a.blocks.same _ e _ l r))) z

theorem grouped (a : Splice.Sound n (κ,cuts,pos)) :
    Ranges n κ cuts (pinAt κ cuts) (single n κ cuts pos) := by
  refine ⟨a.blocks,fun _ _ => rfl,?_⟩
  intro k b i w m
  let o := pos (k*n+i)
  have c (j) (t : j < cut cuts (k+1) - cut cuts k) (e : κ.2.2 (cut cuts k+j) i ≠ 0) :
      pos (k*n+i) = cut cuts k+j :=
    written a b (Nat.le_add_right _ _) (by omega) i w m e
  rw [single]
  simp only [decide_eq_true_eq]
  split
  next l =>
    symm;refine sum_eq_zero fun j t => ?_
    by_contra h
    have := c j (mem_range.mp t) h
    omega
  split
  next l =>
    have r : o-cut cuts k < cut cuts (k+1)-cut cuts k := by unfold o;omega
    rw [sum_eq_single_of_mem (o-cut cuts k) (mem_range.mpr r)]
    · rw [Nat.add_sub_of_le (show cut cuts k ≤ o from by unfold o;omega)]
    intro j t e
    by_contra h
    have := c j (mem_range.mp t) h
    unfold o at e;omega
  next l =>
    symm;refine sum_eq_zero fun j t => ?_
    by_contra h
    have r := mem_range.mp t
    have := c j r h
    omega

theorem future_correct [NeZero n] (s : Sane n κ) (a : Splice.Sound n (κ,cuts,pos)) :
    RunsAs (future n (κ,cuts,pos)) (bases n κ κ.1) :=
  (grouped a).runs s

/-! Use the same sparse boundary samples and the same pin intervals as the pending exchange. -/
section
open Pages Pages.Compressed
variable {lit : Mem Bool} {X : Postorder.Job F} {M : Mem (Pile F)}

def pivots (v : Pages.Compressed.Lists F) (k : ℕ) :=
  (v.1.1.flags (v.2.2 (v.1.2.2.2 k).1)).1

def displacement (v : Pages.Compressed.Lists F) (S : Pages.Book F) (k i : ℕ) :=
  let d := v.1.2.2
  (S (cut d (k+1)) i).2 - (S (cut d k) i).2

def priorRows (v : Pages.Compressed.Lists F) (S : Pages.Book F) :=
  pushers v.1.1.width v.1.2.2 (pivots v) (displacement v S)

def former (lit : Mem Bool) (X : Postorder.Job F) (M : Mem (Pile F)) :=
  let v := packetStart (lit,X)
  priorRows v (samples M v)

theorem old_pin (v : ValidInput lit X []) (k) (b : k < (table (build lit X)).1)
    (l : cut (table (build lit X)) k ≤ o)
    (r : o < cut (table (build lit X)) (k+1)) :
    (X.flags o).1 = pivots (packetStart (lit,X)) k := by
  have q := (ranking_valid v).exact.walk k b
  rw [v.source.pin _ q.page _ (q.lower.trans l) (r.trans_le q.upper)]
  exact (v.source.pivot _ q.page).symm

theorem old_blocks (v : ValidInput lit X []) :
    Runs.Blocks X.count (fun o => (X.flags o).1) (table (build lit X)) := by
  have q := (ranking_valid v).exact
  refine ⟨q.zero,q.last.trans v.source.last,?_,?_⟩
  · intro k b
    have e : cut (table (build lit X)) (k+1) =
      cut (table (build lit X)) k + len (table (build lit X)) k + 1 := (q.walk k b).add
    omega
  intro k b o s t
  let d := table (build lit X)
  exact (old_pin v k b s t).trans (old_pin v k b (o:=Runs.tip d k)
    (by unfold Runs.tip d;omega) (by unfold Runs.tip d;omega)).symm

theorem old_sum (l : o+m ≤ X.count) (i : Fin X.width) :
    (sums X (o+m) i.val).2 - (sums X o i.val).2 =
      ∑ j ∈ Finset.range m, X.1.2.2 (o+j) i.val := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ,at_next (show o+m < X.count by omega),sum_range_succ,← ih (by omega)]
    dsimp only
    ring

end

/-! The old transfer is computable without enumerating all slots of the uncompressed tape. -/
section
open Pages Pages.Compressed Phys.Reader.Collect.Balance
variable {lit : Mem Bool} {X : Postorder.Job F} {M : Mem (Pile F)}

theorem packed (v : ValidInput lit X []) (g : Uses X.width X.1 M) :
    let a := packetStart (lit,X)
    Ranges X.width X.1 a.1.2.2 (pivots a) (displacement a (samples M a)) := by
  have e := old_blocks v
  let d := table (build lit X)
  let a := packetStart (lit,X)
  refine ⟨e,?_,?_⟩
  · intro k b
    exact (old_pin v k b (e.lower b) ((e.next b).le)).symm
  intro k b i h m
  have t := right_samples v g k b i h m
  let y : Fin X.width := ⟨i,h⟩
  have r : cut d k + (cut d (k+1) - cut d k) = cut d (k+1) :=
    Nat.add_sub_of_le (e.step k b).le
  have w := old_sum (X:=X) (o:=cut d k) (m:=cut d (k+1)-cut d k)
    (r.trans_le (e.upper b)) y
  rw [r] at w
  exact t.trans w

theorem former_correct (v : ValidInput lit X []) (g : Uses X.width X.1 M)
    [NeZero X.width] (s : Sane X.width X.1) :
    RunsAs (former lit X M) (bases X.width X.1 X.count) := (packed v g).runs s

theorem former_count (v : ValidInput lit X []) (M : Mem (Pile F)) :
    (former lit X M).1.2 ≤ 4*(Phys.Bands.rowSet X.width lit).card+2 := by
  exact v.result.2

end

end NR53.Repair.Actual.Middle.Transit
