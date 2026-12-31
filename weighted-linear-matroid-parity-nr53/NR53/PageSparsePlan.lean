import NR53.PageSparseCompact

/-! Enumerating the row indices once suffices for all tests, including adjacent equal pivots on the column side. -/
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

def indexFee (a : Operand F) := rowBill a.2 (rowSet a.2.width a.1).card

theorem paid_info (a : ι → Operand F) :
    Paid F a (fun i => info (a i)) (fun i => indexFee (a i)) := by
  have b : Budget (fun i => indexFee (a i)) := fun _ => row_budget ..
  have w := Fixed.var (F:=F) (X:=Operand F)
  have t := Fixed.var (F:=F) (X:=Operand F × ℕ)
  refine Paid.input.pair (w.snd.fst.snd.fst.fst.enumerate (t.fst.fst.get t.snd) a b ?_)
  exact fun i => (line_size _).trans (le_add_of_nonneg_right
    (mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (line_pos _))))

theorem paid_bits (a : ι → Operand F) :
    Paid F a (fun i => edgeBits (a i).1 (a i).2) (fun i => indexFee (a i)) := by
  have b : Budget (fun i => indexFee (a i)) := fun _ => row_budget ..
  let n := fun i => (a i).2.count
  let h := fun i => line (info (a i)).2.1
  have z (i) : (n i:ℝ)*h i ≤ ((1:ℕ):ℝ)*indexFee (a i) := by
    rw [Nat.cast_one,one_mul,indexFee,rowBill,← row_count]
    exact le_add_of_nonneg_left (zero_le_one.trans (line_pos _))
  refine (paid_info a).seq (Paid.tabulate (n:=n) (f:=fun i j => endsAt (a i).1 (a i).2 j)
    (base:=fun _ => false) b (show Budget h from fun i => line_pos _) 1 z
    Paid.input.fst.snd.fst.fst ((Fixed.bit false).paid _ b) ?_)
  exact (paid_end (fun j : Tick n => (info (a j.1),j.2.val))).congr
    (fun j => row_match _ _)

theorem paid_stops (a : ι → Operand F) :
    Paid F a (fun i => stops (a i).1 (a i).2) (fun i => indexFee (a i)) := by
  have b : Budget (fun i => indexFee (a i)) := fun _ => row_budget ..
  have t := Paid.input.snd.fst.fst.pair (paid_bits a)
  have q := Fixed.var (F:=F) (X:=ℕ × Mem Bool)
  have v := Fixed.var (F:=F) (X:=(ℕ × Mem Bool) × ℕ)
  exact t.seq (Fixed.enumerate q.fst (v.fst.snd.get v.snd) _ b (fun _ => row_count_le ..))

/-! Locate the first occurrence of each axis in a page. If the whole page contains that axis, retain its earlier start. -/
abbrev Stretch (F : Type) := Job F × (ℕ × ℕ) × Mem ℕ

def gate (v : Stretch F) (i k : ℕ) :=
  if decide (k < v.2.1.2) then
    if decide (k < v.2.1.1) then false else (v.1.flags k).2.2.2.2 i
  else true

def entrance (v : Stretch F) (i : ℕ) :=
  let a := Bisect.boundary (gate v i) v.1.count
  if decide (a = v.2.1.1) then v.2.2 i else a

def known (x : Job F) (o : ℕ) :=
  tab 0 x.width (fun i => (sums x o i).1)

def fromTo (x : Job F) (u v : ℕ) : Stretch F := (x,(u,v),known x u)

theorem keep_time (x : Job F) (i : Fin x.width) (g : k ≤ l) (b : l ≤ x.count)
    (v : (sums x l i.val).1 ≤ k) : (sums x k i.val).1 = (sums x l i.val).1 := by
  induction l,g using Nat.le_induction with
  | base => rfl
  | succ l m ih =>
    rw [at_next b] at v ⊢
    dsimp only at v ⊢
    split at v
    next h =>
      rw [ite_eq_left h]
      exact ih (by omega) v
    omega

theorem first_eq (x : Job F) (i : Fin x.width) (g : k ≤ l) (b : l ≤ x.count)
    (v : ∀ u, k ≤ u → u < l →
      ((x.flags u).2.2.2.2 i.val = true ↔ (sums x l i.val).1 ≤ u)) :
    entrance (fromTo x k l) i.val = (sums x l i.val).1 := by
  let a := (sums x l i.val).1
  have u : a ≤ l := seen_by b i
  have t (j) : gate (fromTo x k l) i.val j = true ↔ max k a ≤ j := by
    dsimp only [gate,fromTo]
    simp only [decide_eq_true_eq,max_le_iff]
    split
    next h =>
      split
      · simp_all only [not_le.mpr (by assumption : j < k),false_and,Bool.false_eq_true]
      next w => rw [v j (by omega) h]; change a ≤ j ↔ _;omega
    exact iff_of_true rfl ⟨by omega,by omega⟩
  have c := at_first ((max_le g u).trans b) t
  rw [entrance]
  change Bisect.boundary (gate (fromTo x k l) i.val) (fromTo x k l).1.count = max k a at c
  rw [c]
  simp only [decide_eq_true_eq]
  change (if max k a = k then known x k i.val else max k a) = (sums x l i.val).1
  by_cases h : a ≤ k
  · rw [max_eq_left h,ite_eq_left (show k = k by rfl),known,tab_in _ _ i.isLt]
    exact keep_time x i g b h
  rw [max_eq_right (by omega : k ≤ a),ite_eq_right (by omega : a ≠ k)]

/-! Cost of finding one endpoint in the mask history from two scalar bounds and one axis number. -/
abbrev Endpoint (F : Type) := Stretch F × ℕ

theorem paid_first (q : ι → Endpoint F) :
    Paid F q (fun i => entrance (q i).1 (q i).2) (fun i => (logFactor (q i).1.1.count:ℝ)) := by
  have u := Fixed.var (F:=F) (X:=Endpoint F)
  have g := Fixed.var (F:=F) (X:=Endpoint F × ℕ)
  have e := g.fst.fst.snd.fst
  have r := (g.fst.fst.fst.fst.snd.fst.snd.get g.snd).snd.snd.snd.snd.get g.fst.snd
  have c := (g.snd.lt e.snd).branch ((g.snd.lt e.fst).branch (.bit false) r) (.bit true)
  have k := Bisect.paid (a:=q) (f:=fun i => gate (q i).1 (q i).2)
    (T:=fun _ => 1) (fun _ => le_rfl) u.fst.fst.fst.fst
    (c.paid (fun j : ι × ℕ => (q j.1,j.2)) (fun _ => le_rfl))
  simp only [mul_one] at k
  have s := Fixed.var (F:=F) (X:=Endpoint F × ℕ)
  have b : Budget (fun i => (logFactor (q i).1.1.count:ℝ)) := Budget.of_nat (fun _ => logFactor_pos _)
  exact (Paid.input.pair k).thenFixed
    ((s.snd.eq s.fst.fst.snd.fst.fst).branch (s.fst.fst.snd.snd.get s.fst.snd) s.snd) b

/-! Construct the page plan by scanning only the boundaries and querying each coordinate logarithmically within each page. -/
def buildRow (v : Stretch F) := tab 0 v.1.width (entrance v)

theorem new_row (v : Bands.Compact x.width lit x.1) (h : j < (stops lit x).1) :
    let r := stops lit x
    buildRow (fromTo x (prior r j) (r.2 j+1)) = known x (r.2 j+1) := by
  intro r
  have w := (valid_end h).1
  have l := before_end h
  funext i
  by_cases t : i < x.width
  · change tab 0 x.width _ i = _
    rw [tab_in _ _ t,known,tab_in _ _ t]
    apply first_eq x ⟨i,t⟩ (l.trans (Nat.le_succ _)) w
    intro u a b
    have y := membership v h a (Nat.le_of_lt_succ b) ⟨i,t⟩
    rw [enter_eq h] at y
    exact y
  exact (tab_out _ _ (le_of_not_gt t)).trans (tab_out _ _ (le_of_not_gt t)).symm

abbrev Ledger := Ids × Mem Ids

def blank : Ledger := ((0,fun _ => 0),fun _ => (0,fun _ => 0))

def continueAt (z : Job F × Ids) (j : ℕ) (u : Ledger) : Stretch F :=
  (z.1,(u.1.1,z.2.2 j+1),u.1.2)

def append (z : Job F × Ids) (j : ℕ) (u : Ledger) : Ledger :=
  let r := (z.2.2 j+1,buildRow (continueAt z j u))
  (r,store u.2 j r)

def progress (z : Job F × Ids) := scan blank (append z)

def pagesOf (z : Job F × Ids) := (progress z z.2.1).2

theorem known_zero (x : Job F) : known x 0 = (fun _ => 0) := by
  funext i
  rw [known]
  by_cases h : i < x.width
  · rw [tab_in _ _ h]
    exact Nat.eq_zero_of_le_zero (seen_by (Nat.zero_le _) ⟨i,h⟩)
  rw [tab_out _ _ (le_of_not_gt h)]

def column (x : Job F) (r : Ids) (k : ℕ) : Ids :=
  (r.2 k+1,known x (r.2 k+1))

theorem progress_eq (v : Bands.Compact x.width lit x.1) (h : j ≤ (stops lit x).1) :
    let r := stops lit x
    progress (x,r) j = ((prior r j,known x (prior r j)),tab (0,fun _ => 0) j (column x r)) := by
  let r := stops lit x
  induction j with
  | zero =>
    change blank = ((0,known x 0),tab (0,fun _ => 0) 0 _)
    rw [known_zero,show tab (0,fun _ => 0) 0 (column x r) = (fun _ => (0,fun _ => 0)) by funext i;simp [tab]]
    rfl
  | succ j ih =>
    change append (x,r) j (progress (x,r) j) = _
    rw [ih (by omega)]
    have t := new_row v h
    dsimp only [fromTo] at t
    dsimp only [append,continueAt,r]
    rw [t,prior_succ]
    exact congrArg (fun u => (column x r j,u)) (tab_succ (0,fun _ => 0) (column x r) j)

theorem packed (v : Bands.Compact x.width lit x.1) :
    pagesOf (x,stops lit x) = packPages x.width (stops lit x) (sums x) :=
  congrArg Prod.snd (progress_eq v le_rfl)

/-! Compute the directory in logarithmic time per coordinate per page, including the exceptional case of empty input. -/
def rowTime (x : Job F) := line x.width * (logFactor x.count:ℝ)

theorem row_min (x : Job F) : 1 ≤ rowTime x := by
  have b : (1:ℝ) ≤ logFactor x.count := by exact_mod_cast logFactor_pos _
  exact one_le_mul_of_one_le_of_one_le (line_pos _) b

theorem paid_row (a : ι → Stretch F) :
    Paid F a (fun i => buildRow (a i)) (fun i => rowTime (a i).1) := by
  let n := fun i => (a i).1.width
  let b := fun i => (logFactor (a i).1.count:ℝ)
  have y : Budget b := Budget.of_nat (fun _ => logFactor_pos _)
  have c (i) : (n i:ℝ)*b i ≤ ((1:ℕ):ℝ)*rowTime (a i).1 := by
    rw [Nat.cast_one,one_mul]
    exact mul_le_mul_of_nonneg_right (line_size _) (y.nonneg _)
  have u : Budget (fun i => rowTime (a i).1) := fun _ => row_min _
  refine Paid.tabulate (n:=n) (base:=fun _ => 0) (f:=fun i => entrance (a i)) u y 1 c
    Paid.input.fst.fst.snd.fst.fst ((Fixed.num 0).paid _ u) ?_
  exact paid_first _

abbrev TickRow (F : Type) := ((Job F × Ids) × ℕ) × Ledger

theorem paid_append (a : ι → TickRow F) :
    Paid F a (fun i => append (a i).1.1 (a i).1.2 (a i).2)
      (fun i => rowTime (a i).1.1.1) := by
  have b : Budget (fun i => rowTime (a i).1.1.1) := fun _ => row_min _
  have x := Fixed.var (F:=F) (X:=TickRow F)
  have k := (x.fst.fst.snd.snd.get x.fst.snd).inc (.num 1)
  have r := x.fst.fst.fst.pair ((x.snd.fst.fst.pair k).pair x.snd.fst.snd)
  have y := (k.paid a b).pair ((r.paid a b).seq (paid_row _))
  have t := Fixed.var (F:=F) (X:=(ℕ × Mem Ids) × Ids)
  exact y.pair ((((x.fst.snd.pair x.snd.snd).paid a b).pair y).thenFixed
    (t.fst.snd.put t.fst.fst t.snd) b)

def pageFee (x : Job F) (j : ℕ) := (j+1:ℝ)*rowTime x

theorem paid_pages (a : ι → Job F × Ids) :
    Paid F a (fun i => pagesOf (a i)) (fun i => pageFee (a i).1 (a i).2.1) := by
  let n := fun i => (a i).2.1
  let G := fun i => pageFee (a i).1 (a i).2.1
  have y : Budget (fun i => rowTime (a i).1) := fun _ => row_min _
  have u : Budget G := fun i => one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (Nat.cast_nonneg _)) (y i)
  have s : Fixed F (fun _ : Job F × Ids => ((0,fun _ => 0) : Ids)) :=
    (Fixed.num 0).pair (Fixed.num 0).empty
  suffices Paid F a (fun i => progress (a i) (n i)) G from this.snd
  refine Paid.loop (s:=fun i => progress (a i)) (n:=n) u y 1 ?_ Paid.input.snd.fst
    ((s.pair s.empty).paid a u) (paid_append _)
  intro i;rw [Nat.cast_one,one_mul]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (y.nonneg i)

/-! Build both the page boundaries and the entry directory, with an explicit charge for the split table. -/
def planBill (δ : ℝ) (x : Job F) (d l : ℕ) :=
  rowBill x d + pageFee x (4*d+2) + charge δ x.width (4*d+2) l

def packetStart (v : Operand F) := (bareRank (ranks v.1 v.2),stops v.1 v.2)

theorem plan_bounds (v : ValidInput lit x U) (e : 0 < δ) :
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

theorem bare_pages (x : Job F) (r : Ids) :
    pagesOf (bare x,r) = pagesOf (x,r) := rfl

theorem paid_layout (e : 0 < δ) (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) :
    Paid F (fun i => thin (a i)) (fun i => packetStart (a i))
      (fun i => planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length) := by
  let B := fun i => planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length
  have q := Paid.input (F:=F) (a:=fun i => thin (a i)) (T:=B)
  have y := (paid_stops (fun i => thin (a i))).mono (fun i => (plan_bounds (w i) e).1)
  have t := (q.snd.pair y).seq ((paid_pages _).mono (fun i => (plan_bounds (w i) e).2.1))
  have p : Paid F (fun i => thin (a i)) (fun i => build (a i).1 (a i).2) B :=
    (y.fst.pair q.snd.fst.snd.fst.fst).pair
      (q.snd.snd.snd.fst.pair (t.congr (fun i => (bare_pages _ _).trans (packed (w i).compact))))
  have r := p.seq ((paid_table F _).mono (fun i => (plan_bounds (w i) e).2.2))
  exact (q.snd.pair (p.pair r)).pair y

/-! Connect the single-execution layout, prefix computation and materialization programs. The caller must supply charged code for the coefficient sums. -/
def directoryFee (δ : ℝ) (a : Operand F) (l : ℕ) :=
  let d := (rowSet a.2.width a.1).card
  planBill δ a.2 d l + finalBill δ a.2 d l

theorem paid_from_sums {Y : Type} {y : ι → Y} (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, ValidInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i))
    (u : Paid F y (fun i => thin (a i)) T) (v : Paid F (fun i => (y i,packetStart (a i))) S T)
    (h : ∀ i, directoryFee δ (a i) (Z i).length ≤ T i) :
    Paid F y (fun i => ((a i).2.refreshed,(update (a i).1 (a i).2).1)) T := by
  have g₁ (i) : 0 ≤ planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length :=
    (zero_le_one.trans (row_budget ..)).trans (plan_bounds (w i) e).1
  have g₂ (i) : 0 ≤ finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length := by
    apply le_trans _ (package (w i) e).2.2
    exact zero_le_one.trans (bill_budget ..)
  have t := u.seq ((paid_layout e a Z w).mono (fun i =>
    (le_add_of_nonneg_right (g₂ i)).trans (h i)))
  have b := (Paid.input.pair t).seq v
  exact (t.fst.pair (t.snd.pair b)).seq ((paid_final e a Z w S g).mono (fun i =>
    (le_add_of_nonneg_left (g₁ i)).trans (h i)))

end Compressed
end Pages

end NR53.Postorder.Split
