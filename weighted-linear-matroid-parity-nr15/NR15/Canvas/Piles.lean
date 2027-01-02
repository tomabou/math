import NR15.Canvas.Pass
import NR53.WideLabShortCompute

/- Reuse WideLabShortCompute's paid layout and issuance, at the bill
of the revised compressed kernel on the identical input. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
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


structure CanvasGrants (δ : ℝ) (a : Operand F) (l D h : ℕ) (T : ℝ) : Prop where
  index : indexFee a ≤ T
  pages : pageFee a.2 (stops a.1 a.2).1 ≤ T
  work : Split.work (build a.1 a.2) ≤ T
  samples : sumFee a.2.width h (table (build a.1 a.2)).1 ≤ T
  ranks : rankBill (Compressed.ranks a.1 a.2) ≤ T
  pass : NR15.Canvas.passCharge (9/4+δ) (passOf a).1 D ≤ T
  emit : emission a l ≤ T

theorem canvas_compute (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) (D h : ι → ℕ)
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, CanvasGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => minimal (a i).1 (a i).2 (S i))
      (fun i => update (a i).1 (a i).2) T := by
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have v := ((elementary F).paid_preprocess E).mono (fun i => (p i).work)
  have r := v.snd.congr (fun i => same_argument (w i) (g i))
  have t := NR15.Canvas.canvas_paid_collect (square_product F δ e) (by linarith)
    (fun i => passOf (a i)) D (fun i => short_pass (w i) (b i))
  exact v.fst.pair (r.pair (r.seq (t.mono (fun i => (p i).pass))))

theorem canvas_final (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) (D h : ι → ℕ)
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, CanvasGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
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
  have v := k.pair (y.seq (canvas_compute e a Z w S g D h b p))
  have t := v.seq ((survey_paid_packet a Z w).mono (fun i => (p i).emit))
  have u := v.seq ((survey_paid_spots a Z w).mono (fun i => (p i).emit))
  exact t.fst.pair (t.snd.pair u)

/-! Read and lay out the postorder from indexed physical piles. -/
theorem canvas_layout (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i))
    (D h : ι → ℕ) (p : ∀ i, CanvasGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => thin (a i)) (fun i => packetStart (a i)) T := by
  have q := Paid.input (F:=F) (a:=fun i => thin (a i)) (T:=T)
  have y := (paid_stops (fun i => thin (a i))).mono (fun i => (p i).index)
  have t := (q.snd.pair y).seq ((paid_pages _).mono (fun i => (p i).pages))
  have v : Paid F (fun i => thin (a i)) (fun i => build (a i).1 (a i).2) T :=
    (y.fst.pair q.snd.fst.snd.fst.fst).pair
      (q.snd.snd.snd.fst.pair (t.congr (fun i => (bare_pages _ _).trans (packed (w i).compact))))
  have r := v.seq ((paid_table F _).mono (fun i => (p i).work))
  exact (q.snd.pair (v.pair r)).pair y

theorem canvas_piles (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (M : ι → Mem (Pile F)) (D h : ι → ℕ)
    (g : ∀ i, Uses (a i).2.width (a i).2.1 (M i))
    (r : ∀ i, Bounded (M i) (a i).2.width (h i))
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, CanvasGrants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => (thin (a i),M i)) (fun i => shortOutput (a i)) T := by
  let E := fun i => (thin (a i),M i)
  let S := fun i => samples (M i) (packetStart (a i))
  have u := Paid.input (F:=F) (a:=E) (T:=T)
  have t := u.fst.seq (canvas_layout a Z w D h p)
  have v := (u.snd.pair t).seq ((paid_samples (fun i => (M i,packetStart (a i))) h r).mono
    (fun i => (p i).samples))
  exact (t.fst.pair (t.snd.pair v)).seq (canvas_final e a Z w S
    (fun i => survey_right_samples (w i) (g i)) D h b p)

theorem canvas_grants (v : OpenInput lit x U) {t : ℝ} {h : ℕ}
    (b : extras x.width x.count (rowSet x.width lit).card U.length h ≤ t)
    (c : NR15.Canvas.passCharge (9/4+δ) (passOf (lit,x)).1 D ≤ t) :
    CanvasGrants δ (lit,x) U.length D h t := by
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
