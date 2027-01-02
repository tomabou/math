import NR15.Root.MdDense

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Mid.Dense

open NR53 NR53.Nested NR53.Nested.Grove Finset
open NR15.Canvas (Short Lookup)
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {w : Grove} {i j k n h t r : ℕ} {s : ℝ} {x : Book F}
  {C G : Grid F}
variable {b : Strip} {z : ι → Grove.Request F} {p : ι → ℕ} {H : ι → ℕ}

def reach (w : Grove) (h : ℕ) := 3*h
def fieldCost (w : Grove) (h i j : ℕ) : ℝ :=
  1 + if w.mask i j then (reach w h:ℝ) else 0
def rowCost (w : Grove) (h i : ℕ) : ℝ :=
  (w.width:ℝ)+1 + (#(w.area i):ℝ) * (reach w h:ℝ)

theorem field_min (w : Grove) (h i j : ℕ) : 1 ≤ fieldCost w h i j :=
  le_add_of_nonneg_right (by split <;> positivity)
theorem row_min (w : Grove) (h i : ℕ) : 1 ≤ rowCost w h i :=
  (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))

theorem fields (w : Grove) (h i : ℕ) :
    ∑ j ∈ range w.width, fieldCost w h i j ≤ rowCost w h i := by
  simp only [fieldCost,rowCost,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,
    card_range,mul_one,area]
  gcongr <;> simp



theorem pay_cell (d : ∀ a, Short (z a).1 (H a)) (i j : ι → ℕ)
    (u : ∀ a, i a < (z a).1.count) :
    Paid F (fun a => ((placed (z a),i a),j a))
      (fun a => take (placed (z a)) (i a) (j a))
      (fun a => fieldCost (z a).1 (H a) (i a) (j a)) := by
  let X := (Panel F × ℕ) × ℕ
  have b : Budget (fun a => fieldCost (z a).1 (H a) (i a) (j a)) := fun a => field_min ..
  have f : Fixed F (fun x : X => x.1.1.1.1.1.mask x.1.2 x.2) := by circuit
  have e : Fixed F (fun x : X => aim x.1.1 x.1.2 x.2) := by circuit
  refine Paid.split b (f.paid _ b) ?_ ?_


  · let Y := {a // (z a).1.mask (i a) (j a) = true}
    have r := b.pull (Subtype.val : Y → ι)
    have y : Fixed F (fun x : X => (here x.1.1 x.1.2).2.1) := by circuit
    have w : Fixed F (fun x : X => (here x.1.1 x.1.2).2.2 (aim x.1.1 x.1.2 x.2).2.1 x.2) := by
      circuit
    refine Paid.split r (y.paid _ r) ?_ ?_
    · refine (w.paid _ (r.pull Subtype.val)).congr ?_
      intro a
      rw [take,ite_eq_left (show (placed (z a.val.val)).1.1.1.mask (i a.val.val) (j a.val.val) = true from a.val.property),ite_eq_left a.property]
    · refine ((e.paid _ (r.pull Subtype.val)).seq (Canvas.pay_val _ (r.pull Subtype.val) ?_)).congr ?_
      · intro a
        have g := cap (C:=(z a.val.val).2.1) (G:=(z a.val.val).2.2)
          (d a.val.val) (u a.val.val) a.property
        dsimp [fieldCost]
        rw [ite_eq_left a.val.property]
        exact (Nat.cast_le.mpr g).trans (le_add_of_nonneg_left zero_le_one)
      · intro a
        rw [take,ite_eq_left (show (placed (z a.val.val)).1.1.1.mask (i a.val.val) (j a.val.val) = true from a.val.property),ite_eq_right a.property]
        rfl
  · refine ((Fixed.lit 0).paid _ (b.pull Subtype.val)).congr ?_
    exact fun a => (ite_eq_right a.property).symm

theorem rows (z : Short w h) :
    ∑ i ∈ range w.count, rowCost w h i ≤ w.overhead + (w.width:ℝ) * h * reach w h := by
  unfold rowCost
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,card_range,← sum_mul]
  apply add_le_add
  · rw [overhead]
    gcongr <;> simp
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast z.volume

theorem pay_row (d : ∀ a, Short (z a).1 (H a)) (i : ι → ℕ)
    (u : ∀ a, i a < (z a).1.count) :
    Paid F (fun a => (placed (z a),i a))
      (fun a => tab 0 (z a).1.width (take (placed (z a)) (i a)))
      (fun a => rowCost (z a).1 (H a) (i a)) := by
  let n := fun a => (z a).1.width
  have b : Budget (fun a => rowCost (z a).1 (H a) (i a)) := fun _ => row_min ..
  refine Paid.sumTab (n:=n) (U:=fun a => fieldCost (z a).1 (H a) (i a))
    (f:=fun a => take (placed (z a)) (i a)) b (fun _ _ _ => field_min ..) 1
    (fun a => by rw [Nat.cast_one,one_mul];exact fields ..)
    Paid.input.fst.fst.fst.fst.fst.snd ((Fixed.lit 0).paid _ b) ?_
  exact pay_cell (z:=fun a : Tick n => z a.1) (fun a => d a.1) (fun a => i a.1)
    (fun a => a.2.val) (fun a => u a.1)

theorem pay_output (d : ∀ a, Short (z a).1 (H a)) (b : Budget T)
    (v : ∀ a, (z a).1.overhead + ((z a).1.width:ℝ) * H a * reach (z a).1 (H a) ≤ T a) :
    Paid F (fun a => placed (z a)) (fun a => output (placed (z a))) T := by
  let n := fun a => (z a).1.count
  refine Paid.sumTab (n:=n) (U:=fun a => rowCost (z a).1 (H a))
    (f:=fun a i => tab 0 (z a).1.width (take (placed (z a)) i)) b (fun _ _ _ => row_min ..) 1
    (fun a => by rw [Nat.cast_one,one_mul]; exact (rows (d a)).trans (v a))
    Paid.input.fst.fst.fst.fst.fst ((Fixed.lit 0).empty.paid _ b) ?_
  exact pay_row (z:=fun a : Tick n => z a.1) (fun a => d a.1) (fun a => a.2.val)
    (fun a => a.2.isLt)



def invoice (w : Grove) (h : ℕ) (s : ℝ) :=
  totalCost s w h + (w.width:ℝ)*h*reach w h
def masked (x : Grove.Request F) := rectangle x.1.count x.1.width
  (fun i j => if x.1.mask i j then x.1.answers x.2.1 x.2.2 i j else 0)

theorem output_eq (x : Grove.Request F) (d : x.1.Sound) :
    output (placed x) = masked x := by
  funext i j
  change rectangle x.1.count x.1.width _ i j = rectangle x.1.count x.1.width _ i j
  by_cases a : i < x.1.count
  · by_cases b : j < x.1.width
    · rw [rectangle_in _ a b,rectangle_in _ a b]
      exact take_eq d a b
    · simp [rectangle,tab,a,b]
  · simp [rectangle,tab,a]

theorem paid_masked (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Grove.Request F) (g : ∀ i, Short (z i).1 (H i)) :
    Paid F z (fun i => masked (z i)) (fun i => invoice (z i).1 (H i) s) := by
  let w := fun i => (z i).1
  have c := (Paid.input (a:=z) (F:=F)).pair
    (Paid.input.fst.seq (((paid_tops w).pair (paid_roots w)).mono
      (fun i => floor s (w i) (H i))))
  have u := c.pair (c.seq (pay_fill P hs z g))
  have a (i) : totalCost s (w i) (H i) ≤ invoice (w i) (H i) s :=
    le_add_of_nonneg_right (by positivity)
  have b : Budget (fun i => invoice (w i) (H i) s) :=
    fun i => ((enough w i).trans (floor ..)).trans (a i)
  exact ((u.mono a).seq (pay_output g b (fun i => add_le_add_left (floor ..) _))).congr
    fun i => output_eq _ (g i).toSound



open NR53.Replace NR53.Replace.Partial NR53.Postorder
def passCharge (s : ℝ) (y : Postorder.Job F) (h : ℕ) :=
  effort y.shape h + invoice y.shape h s

theorem effort_cost (s : ℝ) (y : Postorder.Job F) (d : ℕ) :
    effort y.shape d ≤ passCharge s y d :=
  le_add_of_nonneg_right ((zero_le_one.trans ((enough (fun _ : Unit => y.shape) ()).trans ((floor ..).trans (le_add_of_nonneg_right (by positivity))))))

theorem overhead_cost (s : ℝ) (y : Postorder.Job F) (d : ℕ) :
    y.overhead ≤ passCharge s y d :=
  (effort_min ..).trans (effort_cost ..)

theorem correct (y : Postorder.Job F) :
    masked (y.shape,y.rows,y.previous) = y.vectors := by
  funext i j
  change rectangle y.count y.width _ i j = rectangle y.count y.width _ i j
  by_cases a : i < y.count
  · have f : y.shape.mask i = (y.flags i).2.2.2.2 := tab_in (fun _ => false) (fun t => (y.flags t).2.2.2.2) a
    rw [rectangle,tab_in _ _ a,rectangle,tab_in _ _ a]
    exact congrFun (congrArg (fun g : ℕ → Bool => tab 0 y.width (fun j => if g j then y.table i j else 0)) f) j
  · simp [rectangle,tab,a]

theorem paid_vectors (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Postorder.Job F) (d : ι → ℕ)
    (g : ∀ i, Grounded (z i) (d i)) (p : ∀ i, 0 < (z i).count) :
    Paid F z (fun i => (z i).vectors) (fun i => passCharge s (z i) (d i)) := by
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => passCharge s (z i) (d i))
  have u := (Job.paid_shape z).mono (fun i => overhead_cost s (z i) (d i))
  have v := (paid_previous z d g p).mono (fun i => effort_cost s (z i) (d i))
  let q : ι → Grove.Request F := fun i => ((z i).shape,(z i).rows,(z i).previous)
  have l := paid_masked P hs q (H:=d) (fun i => Canvas.ready (g i).sound (g i).low)
  exact (u.pair (y.snd.snd.snd.pair v)).seq ((l.congr (fun i => correct (z i))).mono
    (fun i => le_add_of_nonneg_left (zero_le_one.trans
      ((Job.enough z i).trans (effort_min ..)))))



end NR15.Root.Mid.Dense
namespace NR15.Root.Mid.Dense
open NR53 NR53.Replace NR53.Replace.Partial NR53.Postorder
open Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {s : ℝ}

theorem canvas_paid_input (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (z : ι → Postorder.Job F) (d : ι → ℕ) (pos : ∀ i, 0 < (z i).count)
    (good : ∀ i, Grounded (z i) (d i)) :
    Paid F z (fun i => (z i).arg) (fun i => passCharge s (z i) (d i)) := by
  have m (i) := (overhead_cost s (z i) (d i))
  have b := (Job.enough z).grow m
  have y := Paid.input (F:=F) (a:=z) (T:=fun i => passCharge s (z i) (d i))
  have a := (Job.paid_actions z).mono m
  have g := ((Job.paid_signed z).mono m).pair ((Fixed.bit false).empty.paid z b)
  have v := paid_vectors P hs z d good pos
  exact (y.fst.fst.pair (y.fst.snd.fst.fst.pair (a.pair ((Job.paid_bids z).mono m)))).pair (g.pair v)

theorem canvas_paid_task (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Job F × Grid ℤ)
    (d : ι → ℕ) (pos : ∀ i, 0 < (q i).1.count) (good : ∀ i, Grounded (q i).1 (d i)) :
    Paid F q (fun i => (q i).1.together (q i).2)
      (fun i => passCharge s (q i).1 (d i)) := by
  let z := fun i => (q i).1
  have a := Paid.input (F:=F) (a:=q) (T:=fun i => passCharge s (z i) (d i))
  have b := (Job.enough z).grow (fun i => (overhead_cost s (z i) (d i)))
  have v := (a.fst.seq (canvas_paid_input P hs z d pos good)).pair a.snd
  have w := Fixed.var (F:=F) (X:=Adaptive.Input F × Grid ℤ)
  have f := Fixed.var (F:=F) (X:=(Adaptive.Input F × Grid ℤ) × ℕ)
  have row := (f.fst.fst.fst.snd.snd.fst.get f.snd).pair (f.fst.snd.get f.snd)
  have base := (((Fixed.bit (F:=F) (X:=Adaptive.Input F × Grid ℤ) false).empty.pair
    ((Fixed.int 0).pair (Fixed.int 0))).pair (Fixed.int 0).empty)
  have n (i) : ((z i).count:ℝ) ≤ passCharge s (z i) (d i) :=
    (le_add_of_nonneg_right zero_le_one).trans (((z i).sizes.1).trans (overhead_cost s (z i) (d i)))
  have r := v.seq (w.fst.fst.fst.payTab base row _ b n)
  have l := Fixed.var (F:=F) (X:=Postorder.Job F)
  have u := Fixed.var (F:=F) (X:=Postorder.Job F × ℕ)
  have b₀ := a.fst.seq (l.fst.fst.payTab (Fixed.int 0).empty
    (u.fst.fst.snd.fst.snd.get u.snd).snd.fst _ b n)
  exact (v.fst.fst.fst.pair (v.fst.fst.snd.fst.pair (r.pair b₀))).pair v.fst.snd


open Adaptive
theorem canvas_paid_positive (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Pass F) (d : ι → ℕ)
    (good : ∀ i, Trusted (q i) (d i)) (a : ∀ i, 0 < (q i).1.count) :
    Paid F q (fun i => (Delayed.written ((q i).1.together (q i).2),
      (Delayed.solve ((q i).1.together (q i).2)).2.1))
      (fun i => passCharge s (q i).1 (d i)) := by
  have u := canvas_paid_task P hs q d a (fun i => (good i).ground)
  have v := (Paid.input (a:=q)).fst.seq ((Job.paid_shape (fun i => (q i).1)).mono
    (fun i => overhead_cost s (q i).1 (d i)))
  exact (v.pair u).seq ((paid_receipt (fun i => (q i).1.shape)
    (fun i => (q i).1.together (q i).2) d (fun i => (good i).valid (a i)) a
    (fun i => Job.positive (good i).ground.sound (a i))).mono (fun i => effort_cost ..))

/-! Include the empty case in the paid compressed pass. -/
theorem canvas_paid_collect (P : ProductSpec F s (fun n b => b ≤ n)) (hs : 2 < s)
    (q : ι → Postorder.Pass F) (d : ι → ℕ) (good : ∀ i, Trusted (q i) (d i)) :
    Paid F q (fun i => (q i).1.collect (q i).2)
      (fun i => passCharge s (q i).1 (d i)) := by
  let z := fun i => (q i).1
  have v := Fixed.var (F:=F) (X:=Postorder.Pass F)
  have b := (Job.enough z).grow (fun i => overhead_cost s (z i) (d i))
  let t := fun i => decide ((z i).count = 0)
  have h : Paid F q t (fun i => passCharge s (z i) (d i)) :=
    (v.fst.fst.fst.eq (.num 0)).paid q b
  let D := {i // t i = false}
  let x := fun i : D => q i
  have a (i : D) : 0 < (x i).1.count :=
    Nat.pos_of_ne_zero (of_decide_eq_false i.property)
  have y := Job.paid_empty (fun i : {i // t i = true} => q i)
  have f := canvas_paid_positive P hs x (fun i => d i) (fun i => good i) a
  exact (Paid.choose (b:=fun i => (z i).emptyReceipt)
    (d:=fun i => (Delayed.written ((z i).together (q i).2),
      (Delayed.solve ((z i).together (q i).2)).2.1)) b h
    (y.mono (fun i => overhead_cost s (z i) (d i))) f).congr
    (fun i => by simp only [t,z,decide_eq_true_eq,Job.collect])

end NR15.Root.Mid.Dense
namespace NR53.Postorder.Split.Pages.Compressed
open NR53.Postorder.Split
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
variable {lit : Mem Bool} {d₀ : ℕ}
open Branched.Reduce
variable {m₀ : ℕ} {c₀ : Fin x.width}
variable {U : List (Fin x.width)} {δ : ℝ}
open Replace
variable {z' : Record F} {i₀ : Fin x.width}
variable {y₀ : Draft F}
open Phys.Reader.Collect.Balance
variable {D r₀ : ℕ}


structure HybridGrants (δ : ℝ) (a : Operand F) (l D h : ℕ) (T : ℝ) : Prop where
  index : indexFee a ≤ T
  pages : pageFee a.2 (stops a.1 a.2).1 ≤ T
  work : Split.work (build a.1 a.2) ≤ T
  samples : sumFee a.2.width h (table (build a.1 a.2)).1 ≤ T
  ranks : rankBill (Compressed.ranks a.1 a.2) ≤ T
  pass : NR15.Root.Mid.Dense.passCharge (9/4+δ) (passOf a).1 D ≤ T
  emit : emission a l ≤ T

theorem hybrid_compute (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) (D h : ι → ℕ)
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, HybridGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => minimal (a i).1 (a i).2 (S i))
      (fun i => update (a i).1 (a i).2) T := by
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have v := ((elementary F).paid_preprocess E).mono (fun i => (p i).work)
  have r := v.snd.congr (fun i => same_argument (w i) (g i))
  have t := NR15.Root.Mid.Dense.canvas_paid_collect (square_product F δ e) (by linarith)
    (fun i => passOf (a i)) D (fun i => short_pass (w i) (b i))
  exact v.fst.pair (r.pair (r.seq (t.mono (fun i => (p i).pass))))

theorem hybrid_final (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) (D h : ι → ℕ)
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, HybridGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => readyData (a i) (S i)) (fun i => shortOutput (a i)) T := by
  let B := fun i => readyData (a i) (S i)
  have q := Paid.input (F:=F) (a:=B) (T:=T)
  have k := q.fst.fst
  have r := q.fst.seq ((paid_ranks (fun i => bareRank (ranks (a i).1 (a i).2))
    (fun i => bare_ranks _ (survey_ranking_valid (w i)))).mono
    (fun i => (p i).ranks))
  have r := r.congr (fun i => bare_bids (ranks (a i).1 (a i).2))
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have y : Paid F B E T :=
    (q.fst.snd.fst.pair (q.snd.fst.pair (k.fst.snd.fst.snd.pair (q.snd.snd.pair r)))).pair
      (k.snd.fst.pair k.snd.snd.snd)
  have v := k.pair (y.seq (hybrid_compute e a Z w S g D h b p))
  have t := v.seq ((survey_paid_packet a Z w).mono (fun i => (p i).emit))
  have u := v.seq ((survey_paid_spots a Z w).mono (fun i => (p i).emit))
  exact t.fst.pair (t.snd.pair u)

/-! Read and lay out the postorder from indexed physical piles. -/
theorem hybrid_layout (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i))
    (D h : ι → ℕ) (p : ∀ i, HybridGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => thin (a i)) (fun i => packetStart (a i)) T := by
  have q := Paid.input (F:=F) (a:=fun i => thin (a i)) (T:=T)
  have y := (paid_stops (fun i => thin (a i))).mono (fun i => (p i).index)
  have t := (q.snd.pair y).seq ((paid_pages _).mono (fun i => (p i).pages))
  have v : Paid F (fun i => thin (a i)) (fun i => build (a i).1 (a i).2) T :=
    (y.fst.pair q.snd.fst.snd.fst.fst).pair
      (q.snd.snd.snd.fst.pair (t.congr (fun i => (bare_pages _ _).trans (packed (w i).compact))))
  have r := v.seq ((paid_table F _).mono (fun i => (p i).work))
  exact (q.snd.pair (v.pair r)).pair y

theorem hybrid_piles (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (M : ι → Mem (Pile F)) (D h : ι → ℕ)
    (g : ∀ i, Uses (a i).2.width (a i).2.1 (M i))
    (r : ∀ i, Bounded (M i) (a i).2.width (h i))
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, HybridGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => (thin (a i),M i)) (fun i => shortOutput (a i)) T := by
  let E := fun i => (thin (a i),M i)
  let S := fun i => samples (M i) (packetStart (a i))
  have u := Paid.input (F:=F) (a:=E) (T:=T)
  have t := u.fst.seq (hybrid_layout a Z w D h p)
  have v := (u.snd.pair t).seq ((paid_samples (fun i => (M i,packetStart (a i))) h r).mono
    (fun i => (p i).samples))
  exact (t.fst.pair (t.snd.pair v)).seq (hybrid_final e a Z w S
    (fun i => survey_right_samples (w i) (g i)) D h b p)

theorem hybrid_grants (v : OpenInput lit x U) {t : ℝ} {h : ℕ}
    (b : extras x.width x.count (rowSet x.width lit).card U.length h ≤ t)
    (c : NR15.Root.Mid.Dense.passCharge (9/4+δ) (passOf (lit,x)).1 D ≤ t) :
    HybridGrants δ (lit,x) U.length D h t := by
  let d := (rowSet x.width lit).card
  let l := U.length
  let q := 4*d+2+l
  have a := (extras_bound x l h d).trans b
  have p := (le_add_of_nonneg_right (zero_le_one.trans (sum_min ..))).trans a
  have i := zero_le_one.trans (row_budget x d)
  have j := zero_le_one.trans (row_min x)
  have u := zero_le_one.trans (unit_budget x)
  have w : 0 ≤ pageFee x (4*d+2) := mul_nonneg (by positivity) j
  have m : 0 ≤ ((q:ℝ)+1)*rankUnit x := mul_nonneg (by positivity) u
  have e := zero_le_one.trans (bill_budget x d l)
  have r := (le_add_of_nonneg_right (add_nonneg m e)).trans p
  have z := (le_add_of_nonneg_left (add_nonneg i w)).trans p
  have y := (le_add_of_nonneg_left (add_nonneg (add_nonneg i w) (add_nonneg m e))).trans a
  have f : (table (build lit x)).1 ≤ q := v.result.2
  refine ⟨(le_add_of_nonneg_right w).trans r,?_,(planning_bound v h).trans b,?_,?_,c,
    (le_add_of_nonneg_left m).trans z⟩
  · exact (mul_le_mul_of_nonneg_right
      (add_le_add (Nat.cast_le.mpr (stops_bound v.compact)) le_rfl) j).trans
      ((le_add_of_nonneg_left i).trans r)
  · exact (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr f) le_rfl)
      (zero_le_one.trans (value_min ..))).trans y
  · exact (mul_le_mul_of_nonneg_right (add_le_add (Nat.cast_le.mpr f) le_rfl) u).trans
      ((le_add_of_nonneg_right e).trans z)

end NR53.Postorder.Split.Pages.Compressed
