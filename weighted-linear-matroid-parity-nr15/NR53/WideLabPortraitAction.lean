import NR53.PageSparseBare
import NR53.WideLabPrimal

/-! Old-coordinate products need only an incoming postorder. No assumption on the choice of future pivots is used. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Postorder.Split
open Finset
variable {F : Type} [Field F] [DecidableEq F] {n o j t k l m : ℕ}
variable {w : Plan} {a b : Cursor} {i : ℕ}
open Skew Wedge Wedge.Spin Nested Front Phys Packing Branched.Restitch
open scoped Classical
variable {x : Job F} {e : Fin n ≃ Fin x.width} {s p π : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)} {A : Form F (Fin n → F)} {Z W : List (Fin n)} {r : Bool}
  {d : Table} {c : Fin n}
variable {H : Type} {ι : Type*} {T : ι → ℝ}
variable {f : Access F H} {z : DataSet F H} {y : H} {g : Datum F H}
open Phys.Bands
namespace Pages
namespace Compressed
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}
open Phys.Reader.Collect.Balance
variable {M : Mem (Pile F)}

structure Portrait (lit : Mem Bool) (x : Job F) (U : List (Fin x.width)) : Prop where
  prepared : ∃ b α π q P A₀ H W,
    Prepared x (Equiv.refl _) b α π q (sides lit x) P A₀ H U W
  compact : Bands.Compact x.width lit x.1
  padded : Peel.Padded x.width x.1

theorem Portrait.duration (a : Portrait lit x U)
    (g : Bands.Compact x.width lit x.1) (b : j < (stops lit x).1)
    (v : prior (stops lit x) j ≤ k) (w : k ≤ (stops lit x).2 j) :
    readTime (storage lit x) j (k+1) - readTime (storage lit x) j k = (x.flags k).2.2.2.1 := by
  rw [fee b w]
  rcases w.eq_or_lt with rfl|w
  · simp [readTime,storage]
  rw [fee b w]
  obtain ⟨_,α,_,_,_,_,_,_,t⟩ := a.prepared
  have z : k+1 < 0+α.nodes := by
    rw [Nat.zero_add,← t.length]
    exact Nat.lt_of_le_of_lt w (valid_end b).1
  rw [sub_eq_iff_eq_add,add_comm]
  exact t.tape.same_rate (Nat.zero_le _) z (one_page g b v (Nat.le_succ _) w).2

theorem Portrait.source (w : Portrait lit x U) :
    Source (access F) x (Equiv.refl _) (sides lit x) (prepare lit x) := by
  have g := w.compact
  refine ⟨outline g,rfl,rfl,w.padded,?_,?_,?_,?_⟩
  · intro j b
    change j < (stops lit x).1 at b
    change (x.flags ((stops lit x).2 j)).1 = (x.flags (start (build lit x) j)).1
    rw [start_eq b.le]
    exact (one_page g b le_rfl (before_end b) le_rfl).2.symm
  · intro j b k _ r
    change j < (stops lit x).1 at b
    change k < stop (build lit x) j at r
    rw [stop_eq b] at r
    exact fee b (Nat.le_of_lt_succ r)
  · intro j b k v r
    change j < (stops lit x).1 at b
    change k < stop (build lit x) j at r
    change start (build lit x) j ≤ k at v
    rw [stop_eq b] at r
    rw [start_eq b.le] at v
    exact w.duration g b v (Nat.le_of_lt_succ r)
  intro j b k _ r i _
  change j < (stops lit x).1 at b
  change k < stop (build lit x) j at r
  rw [stop_eq b] at r
  have t := (Nat.le_of_lt_succ r).trans_lt (valid_end b).1
  change (sums x (k+1) i.val).2 - (sums x k i.val).2 =
    rectangle x.count x.width x.1.2.2 k i.val
  rw [at_next t,rectangle_in _ t i.isLt]
  exact add_sub_cancel_left _ _

theorem Portrait.partition (v : Portrait lit x U) : Exact (build lit x) (table (build lit x)) := by
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := v.prepared
  exact v.source.prepared a

theorem Portrait.bound (v : Portrait lit x U) :
    (table (build lit x)).1 ≤ 4*(rowSet x.width lit).card+2+U.length := by
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := v.prepared
  exact (v.partition.count.trans_eq (v.source.bound a)).trans
    (Nat.add_le_add_right (stops_bound v.compact) _)

theorem Portrait.charge_le (v : Portrait lit x U) (h : 0 < δ) :
    account δ (build lit x) ≤ charge δ x.width (4*(rowSet x.width lit).card+2) U.length := by
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := v.prepared
  have u := v.source.account (δ:=δ) a
  change account δ (build lit x) = charge δ x.width (stops lit x).1 U.length at u
  rw [u]
  exact charge_mono h le_rfl (stops_bound v.compact) le_rfl

theorem prior_ranking_valid (v : Portrait lit x U) : ProperRanks (ranks lit x) :=
  proper_ranks v.source.toOutline v.partition

/-! Use the sparse cumulative entries over intervals with one pivot. -/
theorem prior_one_change (v : Portrait lit x U) (g : Uses x.width x.1 M)
    (i : Fin x.width) (b : k < x.count) (c : i.val ≠ (x.flags k).1) :
    changeAt M x i.val (k+1) - changeAt M x i.val k = x.1.2.2 k i.val := by
  rw [changeAt,changeAt,neg_sub_neg]
  by_cases h : (x.flags k).2.2.2.2 i.val = true
  · obtain ⟨xs,t,f⟩ := g
    have q := f i
    have u := suffix_end x.1 i.val
    rw [t.1] at u
    rw [← u] at q
    exact by_slot t.2 q (b.trans_eq t.1) h c
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := v.prepared
  obtain ⟨j,r,p⟩ := a.point b
  have y := p.small i h
  change rectangle x.count x.width x.1.2.2 k i.val = 0 at y
  rw [rectangle_in _ b i.isLt] at y
  rw [suffix_succ]
  rw [ite_eq_right (show ¬(x.1.2.1.2 k).2.2.2.2 i.val = true from h),add_zero,sub_self,y]

theorem prior_interval_change (v : Portrait lit x U) (g : Uses x.width x.1 M)
    (i : Fin x.width) (a : j ≤ k) (b : k ≤ x.count)
    (h : ∀ o, j ≤ o → o < k → i.val ≠ (x.flags o).1) :
    changeAt M x i.val k - changeAt M x i.val j = (sums x k i.val).2 - (sums x j i.val).2 := by
  induction k,a using Nat.le_induction with
  | base => simp
  | succ k r ih =>
    have q := ih (by omega) (fun o u w => h o u (by omega))
    have t := prior_one_change v g i b (h k r (Nat.lt_succ_self _))
    rw [at_next b]
    dsimp only
    rw [← t]
    linear_combination q

theorem prior_duration_sum (v : Portrait lit x U)
    (i : Fin x.width) (p₀ : j < pages (build lit x))
    (a : start (build lit x) j ≤ k) (b : k ≤ l) (c : l ≤ stop (build lit x) j) :
    suffix x.1 i.val k = suffix x.1 i.val l +
      spanOf (readTime (storage lit x) j) k l (enter (build lit x) j i.val) := by
  induction l,b using Nat.le_induction with
  | base => rw [span_zero,add_zero]
  | succ l r ih =>
    have y : l < stop (build lit x) j := c
    have t := v.source.duration _ p₀ l (a.trans r) y
    change readTime (storage lit x) j (l+1) - readTime (storage lit x) j l = _ at t
    have q := v.source.member _ p₀ l (a.trans r) y i
    change (x.1.2.1.2 l).2.2.2.2 i.val = true ↔ enter (build lit x) j i.val ≤ l at q
    rw [ih y.le,span_next _ _ r,t,suffix_succ x.1 i.val l]
    by_cases z : enter (build lit x) j i.val ≤ l
    · rw [ite_eq_left (q.mpr z),ite_eq_left z]
      change _ + (x.flags l).2.2.2.1 + _ = _
      ring
    rw [ite_eq_right (mt q.mp z),ite_eq_right z]
    ring

theorem prior_span_eq (v : Portrait lit x U) (i : Fin x.width) (h : Slice (build lit x) d k) :
    suffix x.1 i.val (cut d k) = suffix x.1 i.val (cut d (k+1)) +
      partSpan ((x,build lit x,d),stops lit x) k i.val := by
  have y := h.add
  exact prior_duration_sum v i h.page h.lower (by omega) h.upper

/-! The reverse pass gives the old columns at each run boundary. -/
section

theorem prior_stock_at (v : Portrait lit x U) (M : Mem (Pile F))
    (h : j ≤ (table (build lit x)).1) :
    let z := packetStart (lit,x)
    ValidStock M z ((table (build lit x)).1-j) (reverseWalk M z j) := by
  let z := packetStart (lit,x)
  let d := table (build lit x)
  have q := bare_ranks _ (prior_ranking_valid v)
  change j ≤ d.1 at h
  induction j with
  | zero => exact stock_zero M z q
  | succ j ih =>
    have t : d.1-(j+1) < d.1 := by omega
    have e : d.1-j = d.1-(j+1)+1 := by omega
    have a := ih (by omega)
    change ValidStock M z (d.1-j) (reverseWalk M z j) at a
    rw [e] at a
    exact stock_step q a (fun i => prior_span_eq v i (q.exact.walk _ t))

theorem prior_right_samples (v : Portrait lit x U) (g : Uses x.width x.1 M) :
    RightSums lit x (samples M (packetStart (lit,x))) := by
  let z := packetStart (lit,x)
  let d := table (build lit x)
  intro k h i l t
  have a := prior_stock_at v M (le_refl d.1)
  change ValidStock M z (d.1-d.1) (reverseWalk M z d.1) at a
  rw [Nat.sub_self] at a
  let c : Fin x.width := ⟨i,l⟩
  have u := (a c).2
  change k < d.1 at h
  change ((reverseWalk M z d.1).2 (cut d (k+1)) c.val).2 -
    ((reverseWalk M z d.1).2 (cut d k) c.val).2 = _
  refine (congrArg₂ (· - ·) (u (k+1) (Nat.zero_le _) h) (u k (Nat.zero_le _) h.le)).trans ?_
  have q := (prior_ranking_valid v).exact.walk k h
  have b : cut d (k+1) = cut d k + len d k + 1 := q.add
  refine prior_interval_change v g c (j:=cut d k) (k:=cut d (k+1)) (by omega)
    (q.upper.trans (v.source.toOutline.limit q.page)) ?_
  intro o r w
  rw [v.source.pin _ q.page _ (q.lower.trans r) (w.trans_le q.upper)]
  exact fun e => t (e.trans (v.source.pivot _ q.page).symm)

variable {S₀ : Book F}

theorem prior_same_job (v : Portrait lit x U) (y : RightSums lit x S₀) :
    (access F).job (assemble (minimal lit x S₀)) = (access F).job (assemble (prepare lit x)) := by
  let f := access F
  let a := assemble (minimal lit x S₀)
  let b := assemble (prepare lit x)
  let d := table (build lit x)
  have u : ∀ k < d.1, f.flag a k = f.flag b k := by
    intro k h
    have e : f.bid a.1.1.2 (cut a.2 k) = f.bid b.1.1.2 (cut b.2 k) :=
      (prior_ranking_valid v).bid h
    rw [Access.flag,Access.flag,e]
    rfl
  have z : rectangle d.1 x.width (f.field a) = rectangle d.1 x.width (f.field b) := by
    funext k i
    by_cases h : k < d.1
    · by_cases t : i < x.width
      · rw [rectangle_in _ h t,rectangle_in _ h t,Access.field,Access.field]
        by_cases w : i = f.pin (key a k)
        · rw [ite_eq_left w,ite_eq_left (show i = f.pin (key b k) from w)]
        rw [ite_eq_right w,ite_eq_right (show i ≠ f.pin (key b k) from w)]
        exact y k h i t w
      simp only [rectangle,tab_in _ _ h,tab_out _ _ (le_of_not_gt t)]
    simp only [rectangle,tab_out _ _ (le_of_not_gt h)]
  let r : Replace.Directive := (0,fun _ => 0,0,0,fun _ => false)
  have e : tab r d.1 (f.flag a) = tab r d.1 (f.flag b) := by
    funext i
    by_cases h : i < d.1
    · rw [tab_in _ _ h,tab_in _ _ h,u _ h]
    rw [tab_out _ _ (le_of_not_gt h),tab_out _ _ (le_of_not_gt h)]
  exact congrArg₂ (fun t l => (((d.1,(x.width,t),l),x.price,x.changed,x.rows) : Job F)) e z

end

/-! Old packet layout and rank budget before replacement. -/
theorem prior_plan_bounds (v : Portrait lit x U) (e : 0 < δ) :
    let B := planBill δ x (rowSet x.width lit).card U.length
    indexFee (lit,x) ≤ B ∧ pageFee x (stops lit x).1 ≤ B ∧ work (build lit x) ≤ B := by
  have t := zero_le_one.trans (row_budget x (rowSet x.width lit).card)
  have y := zero_le_one.trans (row_min x)
  have c : 0 ≤ charge δ x.width (4*(rowSet x.width lit).card+2) U.length := charge_nn ..
  dsimp only [planBill,pageFee,indexFee]
  refine ⟨le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right c),?_,?_⟩
  · refine le_trans ?_ (le_add_of_nonneg_right c)
    refine le_trans ?_ (le_add_of_nonneg_left t)
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr (stops_bound v.compact)) le_rfl) y
  exact ((work_account (build lit x) e).trans (v.charge_le e)).trans (le_add_of_nonneg_left (by positivity))

theorem prior_paid_layout (e : 0 < δ) (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, Portrait (a i).1 (a i).2 (Z i)) :
    Paid F (fun i => thin (a i)) (fun i => packetStart (a i))
      (fun i => planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length) := by
  let B := fun i => planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length
  have q := Paid.input (F:=F) (a:=fun i => thin (a i)) (T:=B)
  have y := (paid_stops (fun i => thin (a i))).mono (fun i => (prior_plan_bounds (w i) e).1)
  have t := (q.snd.pair y).seq ((paid_pages _).mono (fun i => (prior_plan_bounds (w i) e).2.1))
  have p : Paid F (fun i => thin (a i)) (fun i => build (a i).1 (a i).2) B :=
    (y.fst.pair q.snd.fst.snd.fst.fst).pair
      (q.snd.snd.snd.fst.pair (t.congr (fun i => (bare_pages _ _).trans (packed (w i).compact))))
  have r := p.seq ((paid_table F _).mono (fun i => (prior_plan_bounds (w i) e).2.2))
  exact (q.snd.pair (p.pair r)).pair y

theorem prior_package (v : Portrait lit x U) (e : 0 < δ) :
    let a := (lit,x)
    let B := finalBill δ x (rowSet x.width lit).card U.length
    account δ (build lit x) ≤ B ∧ rankBill (ranks lit x) ≤ B ∧ emission a U.length ≤ B := by
  have u := unit_budget x
  have g := v.bound
  have b := bill_budget x (rowSet x.width lit).card U.length
  dsimp only
  unfold finalBill emission
  have c : 0 ≤ charge δ x.width (4*(rowSet x.width lit).card+2) U.length := charge_nn ..
  refine ⟨(v.charge_le e).trans ?_,?_,?_⟩
  · exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_left c)
    exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr g) le_rfl) (zero_le_one.trans u)
  exact le_add_of_nonneg_left (by positivity)

/-! Construct the smaller old job with all coefficients supplied by the sparse pile probes. -/
def short (lit : Mem Bool) (x : Job F) := (access F).job (assemble (prepare lit x))

theorem prior_emit (e : 0 < δ) (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, Portrait (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) :
    Paid F (fun i => readyData (a i) (S i))
      (fun i => short (a i).1 (a i).2)
      (fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length) := by
  let D := fun i => readyData (a i) (S i)
  let B := fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length
  have q := Paid.input (F:=F) (a:=D) (T:=B)
  have k := q.fst.fst
  have r := q.fst.seq ((paid_ranks (fun i => bareRank (ranks (a i).1 (a i).2))
    (fun i => bare_ranks _ (prior_ranking_valid (w i)))).mono
    (fun i => (prior_package (w i) e).2.1))
  have r := r.congr (fun i => bare_bids (ranks (a i).1 (a i).2))
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have y : Paid F D E B :=
    (q.fst.snd.fst.pair (q.snd.fst.pair (k.fst.snd.fst.snd.pair (q.snd.snd.pair r)))).pair
      (k.snd.fst.pair k.snd.snd.snd)
  have p := y.seq (((elementary F).paid_preprocess E).mono fun i =>
    (work_account _ e).trans (prior_package (w i) e).1)
  exact p.snd.fst.congr fun i => prior_same_job (w i) (g i)

theorem prior_given {Y : Type} {y : ι → Y} (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, Portrait (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i))
    (u : Paid F y (fun i => thin (a i)) T) (v : Paid F (fun i => (y i,packetStart (a i))) S T)
    (h : ∀ i, directoryFee δ (a i) (Z i).length ≤ T i) :
    Paid F y (fun i => short (a i).1 (a i).2) T := by
  have g₁ (i) : 0 ≤ planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length :=
    (zero_le_one.trans (row_budget ..)).trans (prior_plan_bounds (w i) e).1
  have g₂ (i) : 0 ≤ finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length := by
    apply le_trans _ (prior_package (w i) e).2.2
    exact zero_le_one.trans (bill_budget ..)
  have t := u.seq ((prior_paid_layout e a Z w).mono (fun i =>
    (le_add_of_nonneg_right (g₂ i)).trans (h i)))
  have b := (Paid.input.pair t).seq v
  exact (t.fst.pair (t.snd.pair b)).seq ((prior_emit e a Z w S g).mono (fun i =>
    (le_add_of_nonneg_left (g₁ i)).trans (h i)))

theorem prior_fit_bill (v : Portrait lit x U) (e : 0 < δ) (h : ℕ) :
    let B := archiveBill δ (lit,x) U.length h
    directoryFee δ (lit,x) U.length ≤ B ∧
      sumFee x.width h (table (build lit x)).1 ≤ B := by
  have p := price_split δ (lit,x) U.length h
  have a := (zero_le_one.trans (row_budget ..)).trans (prior_plan_bounds v e).1
  have b := (zero_le_one.trans (bill_budget ..)).trans (prior_package v e).2.2
  have c : 0 ≤ directoryFee δ (lit,x) U.length := add_nonneg a b
  refine ⟨(le_add_of_nonneg_right (zero_le_one.trans (sum_min ..))).trans p,?_⟩
  refine le_trans ?_ ((le_add_of_nonneg_left c).trans p)
  exact mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr v.bound) le_rfl)
    (zero_le_one.trans (value_min ..))

theorem paid_short (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, Portrait (a i).1 (a i).2 (Z i)) (M : ι → Mem (Pile F)) (h : ι → ℕ)
    (g : ∀ i, Uses (a i).2.width (a i).2.1 (M i))
    (r : ∀ i, Bounded (M i) (a i).2.width (h i)) :
    Paid F (fun i => (thin (a i),M i))
      (fun i => short (a i).1 (a i).2)
      (fun i => archiveBill δ (a i) (Z i).length (h i)) := by
  let b := fun i => packetStart (a i)
  refine prior_given e a Z w (fun i => samples (M i) (b i))
    (fun i => prior_right_samples (w i) (g i)) Paid.input.fst ?_ (fun i => (prior_fit_bill (w i) e (h i)).1)
  exact (Paid.input.fst.snd.pair Paid.input.snd).seq
    ((paid_samples (fun i => (M i,b i)) h r).mono (fun i => (prior_fit_bill (w i) e (h i)).2))

/-! The short archive computes the entire primal coordinate change represented by the incoming postorder. -/
theorem Portrait.primal
    {α : Spin.Structure (Fin x.width)} {π p s : Fin x.width → ℤ}
    {P₀ : FamilyOut F (Fin x.width)} {A₀ : Ext F (Fin x.width → F) ≃ₗ[F] Ext F (Fin x.width → F)}
    {A : Form F (Fin x.width → F)} {W : List (Fin x.width)}
    (v : Portrait lit x U)
    (h : Prepared x (Equiv.refl _) r α π p s P₀ A₀ A U W) :
    ∃ B : (Fin x.width → F) ≃ₗ[F] (Fin x.width → F), B.toLinearMap = mat A₀ ∧ Replace.Represents x.width (short lit x).1 B := by
  obtain ⟨_,_,_,_,_,_,_,_,a⟩ := v.prepared
  have h₀ := (h.measured.lineAt (FitsInside.surface h.tape.clean.built h.cross)
    (fun z => ⟨z,fun _ => rfl⟩) (confined_id _ ∅) (Set.empty_disjoint _)
    (x.archive (Equiv.refl _)).first).2
  rw [zero_add,← h.length] at h₀
  obtain ⟨B,l,c⟩ := h₀
  have r₁ := v.source.runs a v.partition
  have s := r₁.pastMap (le_refl _)
  rw [r₁.last] at s
  refine ⟨B,l,rfl,?_,?_⟩
  · intro k u
    obtain ⟨j,w⟩ := r₁.old k u
    refine ⟨j,w.pinKey.trans (w.axes j),?_⟩
    have y := (w.values j).trans (Streak.intact (fun t e => w.unit t (Nat.le_of_lt_succ e)))
    rw [Archive.col,Replace.read,w.axes] at y
    exact y
  change Replace.primal (short lit x).1 (short lit x).count = Replace.primal x.1 x.count at s
  rw [s]
  exact c

end Compressed
end Pages

end NR53.Postorder.Split
