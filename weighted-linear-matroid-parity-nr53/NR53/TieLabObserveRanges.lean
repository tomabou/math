import NR53.TieLabObserveDepth
import NR53.StackRunRanges

/-! A uniform local bound quadratic in row count and linear in width, up to two logarithms. It includes postorder multiplication on an unbalanced rectangle. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Observed
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K C D G J R : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)} {root : Fin n → Fin n}
variable {V : Type} [Fintype V] {s : Fin n} {color : Fin n → Bool}
  {times : V → ℤ} {f : V → Fin n → F}
open Wedge.Spin Phys.Reader
variable {π p σ : Fin n → ℤ} {κ : Replace.Packet F} {β : Spin.Structure (Fin n)}
  {r : Bool} {T : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Phys.Reader.Collect Roll
open Branched
variable {X : Type} [Fintype X] {τ : Reprice.Task X n} {a : ℕ}
  {labels : Mem ℕ} {fees : Mem ℤ} {c : Mem F} {l : ℕ} {grid : Grid F}
  {ans : Cabinet F × Grid F} {base : Mem ℕ} {y : Roll.Layer F}
  {κ' : Replace.Packet F} {M₀ : Mem (Pile F)} {β' : Spin.Structure (Fin n)}
open Postorder.Split.Pages Postorder.Split.Pages.Compressed Collect.Splitter
variable {Y : Type} {q : Fin n → Y} {ι : Type*} {δ : ℝ} {time : ι → ℝ}
  {n₀ a₀ b₀ : ι → ℕ} {Z : ι → Cabinet F} {Z₀ : ι → Reduce.Peel.State F}
  {zp : Reduce.Peel.State F} {Y₀ : ι → Roll.Layer F}
open Wedge.Spin.Fold
variable {xs : List (Slip F (Fin n))} {b : Slip F (Fin n)}
  {y₀ : Refill.File F} {z₀ : Cabinet F}

def rate (n a : ℕ) := ((n:ℝ)+1)*((a:ℝ)+1)^2*((logFactor n:ℝ)+1)^2

theorem Enough.reader (g : Enough n z) (s : Source n a z) (u : a ≤ n) :
    readerFee (Roll.layer z) ≤ 34000*rate n a := by
  have c := g.events s u
  have d := (logFactor_mono g.height).trans (stock_le n)
  have p : readerFee (Roll.layer z) ≤
      ((n+12*(n*(2*a+2)+2*(152*n*logFactor n))+4)*(logFactor n+8*logFactor n):ℕ) := by
    simp only [readerFee,Splitter.rate,firstView,s.rapid.size]
    exact Nat.cast_le.mpr (Nat.mul_le_mul (by omega) (by omega))
  refine p.trans ?_
  unfold rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

theorem price_bound (m : δ ≤ 1/2) (u : a ≤ n) :
    Postorder.Split.charge δ n (4*a+2) 0 ≤ 600*rate n a := by
  let r := 0+2*(4*a+2+0)+1
  let t := n+2*(4*a+2+0)+1
  have x : (r:ℝ)^(9/4+δ-1) ≤ (r:ℝ)^2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr (by unfold r;omega))
      (by linarith)
  have y : (t:ℝ) ≤ 9*n+5 := by exact_mod_cast (by unfold t;omega : t ≤ 9*n+5)
  have b : (r:ℝ) = 8*a+5 := by unfold r;push_cast;ring
  have g : WideChoice.tariff (9/4+δ) r t ≤ (8*(a:ℝ)+5)^2*(9*n+5) :=
    (WideChoice.use_plain _ _ _).trans (mul_le_mul (x.trans_eq (congrArg (· ^ 2) b)) y
      (Nat.cast_nonneg _) (by positivity))
  refine (mul_le_mul_of_nonneg_right g (show 0 ≤ (logFactor n:ℝ)+1 by positivity)).trans ?_
  unfold rate
  rw [← sub_nonneg];ring_nf;positivity

theorem sparse_bound (m : δ ≤ 1/2) (u : a ≤ n) :
    sparsePrice δ n (10*n) a 0 (stock n) ≤ 1800*rate n a := by
  have b := price_bound m u
  have h := top_le n
  have d := stock_le n
  unfold sparsePrice
  refine le_trans (b:=2*(600*rate n a) +
    20*((a:ℝ)+0+1)*((10*n:ℕ)+((n:ℝ)+1)*((↑(8*logFactor n:ℕ):ℝ)+↑(8*logFactor n:ℕ)+1))) ?_ ?_
  · simp only [Nat.cast_zero]
    gcongr
  unfold rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

/-! The entire postprocessing of a completed local move is uniformly implementable at the stated rate. The input is just the public answer cabinet. -/
theorem Enough.total (g : Enough n z) (s : Source n a z) (u : a ≤ n)
    (c : (result n z).1.1 ≤ 10*n) (e : 0 < δ) (m : δ ≤ 1/2) :
    bill δ n a z ≤ 36000*rate n a := by
  have v := g.reader s u
  have t := Nat.cast_le (α:=ℝ) |>.mpr (g.packed s)
  rw [result,length] at c
  have h : price δ n a z (stack n z) ≤ sparsePrice δ n (10*n) a 0 (stock n) :=
    price_mono e le_rfl c (row_count u).le le_rfl g.height
  refine (add_le_add (add_le_add (add_le_add v le_rfl) t) (h.trans (sparse_bound m u))).trans ?_
  unfold rate
  push_cast
  rw [← sub_nonneg];ring_nf;positivity

structure Full (n a : ℕ) (z : Cabinet F) : Prop where
  start : Source n a z
  ready : Allowed n a z (stack n z)
  shape : Enough n z
  rows : a ≤ n
  length : (result n z).1.1 ≤ 10*n

theorem full [NeZero n] (s : Uncut.Extra.Prepared n z (grid,base))
    (e : Uncut.Completed J root z ans)
    (x : Uncut.thin z = localInput (emptyPage n a labels fees κ) c α l)
    (v : κ.1 ≤ 10*n)
    (out : Outbook τ q a K W P color (Uncut.thin (conclude z))) :
    Full n a (conclude z) := by
  have y := after s e x
  refine ⟨y,y.grant (z:=conclude z) out,enough s (input_size x v),?_,next_count e out⟩
  obtain ⟨_,_,_,h⟩ := out
  exact h.rows

theorem paid (s : ∀ i, Full (n₀ i) (a₀ i) (Z i)) :
    Paid F (fun i => Uncut.thin (Z i)) (fun i => result (n₀ i) (Z i))
      (fun i => rate (n₀ i) (a₀ i)) := by
  have d : (0:ℝ) < 1/2 := by norm_num
  exact (pay d (fun i => (s i).start) (fun i => (s i).ready)).grow 36000 fun i =>
    by rw [Nat.cast_ofNat];exact (s i).shape.total (s i).start (s i).rows (s i).length d le_rfl

/-! An unchanged postorder packet is sufficient for entry searches. The proof of validity uses its recorded laminar structure and pivots. -/
section
open Postorder.Split Contacts.Remap Branched.Refill
variable {cuts : Postorder.Split.Table} {i j k o : ℕ} {pos : Mem ℕ}
  {sites : ι → Postorder.Split.Table} {p₀ : ι → Mem ℕ} {packets : ι → Replace.Packet F}
  {vs : Fast.Ranges}

def jobAt (n : ℕ) (κ : Replace.Packet F) : Contacts.Remap.Work F :=
  (Retie.job n κ (fun _ => 0),0,id,id)

def layout (n : ℕ) (κ : Replace.Packet F) : Branched.Shrink F :=
  let x := tab 0 n id
  (((n,0),x,x),((n,fun _ => false,fun _ _ => 0),fun _ => 0),κ)

def ranges (n : ℕ) (κ : Replace.Packet F) (cuts : Postorder.Split.Table) (pos : Mem ℕ) :=
  Fast.spans (layout n κ) cuts pos

theorem valid (book : Footprint r κ β root π p σ J C M)
    (z : Runs.Blocks κ.1 (fun o => (κ.2.1.2 o).1) cuts) :
    Runs.Valid (jobAt n κ) cuts := by
  obtain ⟨_,_,_,h,_⟩ := book.saved
  have t := h.taped
  refine ⟨z,?_,fun _ _ => rfl,fun _ _ => rfl,Nat.zero_le _,?_,?_⟩
  · apply Postorder.sound (e:=Equiv.refl _) (L:=β.zone)
    have b := t.span
    rw [zero_add,← book.size] at b
    exact b
  · intro _ _ e
    exact (Bool.false_ne_true e).elim
  intro o b
  obtain ⟨j,_,f,hj,_⟩ := t.colors (Nat.zero_le o)
    (by rw [zero_add,← book.size];exact b)
  change (κ.2.1.2 o).1 = j.val at f
  change rectangle κ.1 n κ.2.2 o j.val = 1 at hj
  rw [rectangle_in _ (show o < κ.1 from b) j.isLt] at hj
  change κ.2.2 o (κ.2.1.2 o).1 = 1
  rwa [f]

theorem active (h : o < κ.1) (e : i < n) :
    i ∈ (jobAt n κ).1.shape.area o ↔
    Runs.Short.bit (layout n κ) o i = true := by
  rw [Runs.area_iff h,and_iff_right (show i < (jobAt n κ).width from e)]
  change (κ.2.1.2 o).2.2.2.2 i = true ↔ (κ.2.1.2 o).2.2.2.2 (tab 0 n id i) = true
  rw [tab_in _ _ e,id_eq]

theorem start_value (v : Runs.Valid (jobAt n κ) cuts)
    (b : k < cuts.1) (e : i < n) :
    Runs.Short.start (layout n κ) cuts k i =
      max (cut cuts k) (sums (jobAt n κ).1 (cut cuts (k+1)) i).1 := by
  have u : cut cuts (k+1) ≤ κ.1 := v.blocks.upper b
  have l := (v.blocks.step _ b).le
  have z := seen_by (x:=(jobAt n κ).1) u (⟨i,e⟩ : Fin n)
  simp only at z
  apply Postorder.Split.Pages.Compressed.at_first (show _ ≤ κ.1 by omega)
  intro o
  simp only [Runs.Short.present,decide_eq_true_eq]
  split
  next y => exact iff_of_false Bool.false_ne_true (by omega)
  split
  next y =>
    have t : cut cuts k ≤ o := by omega
    rw [← active (y.trans_le u) e,v.present b t y e,max_le_iff,and_iff_right t]
  exact iff_of_true rfl (by omega)

/-! Correctness of both interval directories for a normalized local file. No contact or mask is copied as one instruction. -/
theorem correct_ranges (book : Footprint r κ β root π p σ J C M)
    (z : Runs.Blocks κ.1 (fun o => (κ.2.1.2 o).1) cuts)
    (w : Postorder.Split.Pages.Compressed.Tracks (boundPacket n κ) cuts pos)
    (h : κ.2.1.1 = n) (labels : Mem ℕ) (fees : Mem ℤ) (a : ℕ) :
    Fast.Good (emptyPage n a labels fees κ) (ranges n κ cuts pos) := by
  have v := valid book z
  refine ⟨z,?_,?_,?_⟩
  · intro k b i e
    change k < cuts.1 at b
    change i < n at e
    change cut cuts k ≤ Runs.Short.grid (layout n κ) cuts k i ∧
      Runs.Short.grid (layout n κ) cuts k i ≤ cut cuts (k+1)
    rw [Runs.Short.grid_read b e,start_value v b e]
    exact ⟨le_max_left _ _,max_le (z.step _ b).le
      (seen_by (x:=(jobAt n κ).1) (z.upper b) ⟨i,e⟩)⟩
  · intro k b o l u i e
    dsimp only [ranges,Fast.spans] at b l u
    change i < n at e
    have m := u.trans_le (z.upper b)
    change ((jobAt n κ).flags o).2.2.2.2 i = true ↔
      Runs.Short.grid (layout n κ) cuts k i ≤ o
    rw [Runs.Short.grid_read b e,start_value v b e,max_le_iff,and_iff_right l,
      ← v.present b l u e,Runs.area_iff m,and_iff_right (show i < (jobAt n κ).width from e)]
  intro k b o l u i e f
  dsimp only [ranges,Fast.spans] at b l u
  change i < n at e
  change Fast.targets (layout n κ) cuts pos k i = o
  rw [Fast.targets_at b e]
  change pos (k*κ.2.1.1+tab 0 n id i) = o
  rw [h,tab_in _ _ e,id_eq]
  change κ.2.2 o i - (if decide (i = (κ.2.1.2 o).1) then 1 else 0) ≠ 0 at f
  have g : i ≠ (κ.2.1.2 o).1 := by
    intro r
    have t : κ.2.2 o (κ.2.1.2 o).1 = 1 := v.unit o (u.trans_le (z.upper b))
    rw [r,t,ite_eq_left (decide_eq_true rfl),sub_self] at f
    exact f rfl
  rw [ite_eq_right (show decide (i = (κ.2.1.2 o).1) ≠ true from
    fun p => g (of_decide_eq_true p)),sub_zero] at f
  exact w k b o l u i e g f

end

end NR53.Repair.Actual.Observed
