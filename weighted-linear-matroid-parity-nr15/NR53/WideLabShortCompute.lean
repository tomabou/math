import NR53.WideLabShortTrusted
import NR53.WideLabSurveySpotCost

/-! Run the adaptive solver on the compressed postorder prepared from physical sums. -/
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

abbrev passOf (a : Operand F) : Pass F :=
  (access F).arg (assemble (prepare a.1 a.2))

def Shallow (a : Operand F) (D : ℕ) :=
  (passOf a).1.shape.Low D

theorem short_pass (w : OpenInput lit x U)
    (b : Shallow (lit,x) D) : Partial.Trusted (passOf (lit,x)) D := by
  obtain ⟨π,K,u,_,r⟩ := w.licensed
  obtain ⟨_,v⟩ := w.result.1.runs
  exact v.trusted u (r _ _ _ _ _ v w.result.1.marked) b

theorem same_argument (w : OpenInput lit x U) {S : Book F} (v : RightSums lit x S) :
    (access F).arg (assemble (minimal lit x S)) = passOf (lit,x) := by
  exact congrArg Prod.fst (congrArg Prod.snd (survey_same_compute w v))

structure Grants (δ : ℝ) (a : Operand F) (l D h : ℕ) (T : ℝ) : Prop where
  index : indexFee a ≤ T
  pages : pageFee a.2 (stops a.1 a.2).1 ≤ T
  work : Split.work (build a.1 a.2) ≤ T
  samples : sumFee a.2.width h (table (build a.1 a.2)).1 ≤ T
  ranks : rankBill (Compressed.ranks a.1 a.2) ≤ T
  pass : Partial.charge (9/4+δ) (passOf a).1 D ≤ T
  emit : emission a l ≤ T

theorem short_compute (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) (D h : ι → ℕ)
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, Grants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => minimal (a i).1 (a i).2 (S i))
      (fun i => update (a i).1 (a i).2) T := by
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have v := ((elementary F).paid_preprocess E).mono (fun i => (p i).work)
  have r := v.snd.congr (fun i => same_argument (w i) (g i))
  have t := Partial.paid_collect (square_product F δ e) (by linarith)
    (fun i => passOf (a i)) D (fun i => short_pass (w i) (b i))
  exact v.fst.pair (r.pair (r.seq (t.mono (fun i => (p i).pass))))

/-! Reuse one execution to return both the refreshed packet and its guide. -/
def shortOutput (a : Operand F) :=
  (a.2.refreshed,(update a.1 a.2).1,spots a)

theorem short_final (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) (D h : ι → ℕ)
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, Grants δ (a i) (Z i).length (D i) (h i) (T i)) :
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
  have v := k.pair (y.seq (short_compute e a Z w S g D h b p))
  have t := v.seq ((survey_paid_packet a Z w).mono (fun i => (p i).emit))
  have u := v.seq ((survey_paid_spots a Z w).mono (fun i => (p i).emit))
  exact t.fst.pair (t.snd.pair u)

/-! Read and lay out the postorder from indexed physical piles. -/
theorem short_layout (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i))
    (D h : ι → ℕ) (p : ∀ i, Grants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => thin (a i)) (fun i => packetStart (a i)) T := by
  have q := Paid.input (F:=F) (a:=fun i => thin (a i)) (T:=T)
  have y := (paid_stops (fun i => thin (a i))).mono (fun i => (p i).index)
  have t := (q.snd.pair y).seq ((paid_pages _).mono (fun i => (p i).pages))
  have v : Paid F (fun i => thin (a i)) (fun i => build (a i).1 (a i).2) T :=
    (y.fst.pair q.snd.fst.snd.fst.fst).pair
      (q.snd.snd.snd.fst.pair (t.congr (fun i => (bare_pages _ _).trans (packed (w i).compact))))
  have r := v.seq ((paid_table F _).mono (fun i => (p i).work))
  exact (q.snd.pair (v.pair r)).pair y

theorem short_piles (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (M : ι → Mem (Pile F)) (D h : ι → ℕ)
    (g : ∀ i, Uses (a i).2.width (a i).2.1 (M i))
    (r : ∀ i, Bounded (M i) (a i).2.width (h i))
    (b : ∀ i, Shallow (a i) (D i))
    (p : ∀ i, Grants δ (a i) (Z i).length (D i) (h i) (T i)) :
    Paid F (fun i => (thin (a i),M i)) (fun i => shortOutput (a i)) T := by
  let E := fun i => (thin (a i),M i)
  let S := fun i => samples (M i) (packetStart (a i))
  have u := Paid.input (F:=F) (a:=E) (T:=T)
  have t := u.fst.seq (short_layout a Z w D h p)
  have v := (u.snd.pair t).seq ((paid_samples (fun i => (M i,packetStart (a i))) h r).mono
    (fun i => (p i).samples))
  exact (t.fst.pair (t.snd.pair v)).seq (short_final e a Z w S
    (fun i => survey_right_samples (w i) (g i)) D h b p)

/-! Separate nonmatrix expenses of the sparse postorder pass. -/
def extras (n c d l h : ℕ) : ℝ :=
  20*((d:ℝ)+l+1)*(c+((n:ℝ)+1)*((logFactor c:ℝ)+logFactor h+1))

theorem extras_bound (x : Job F) (l h d : ℕ) :
    rowBill x d + pageFee x (4*d+2) +
      (((↑(4*d+2+l:ℕ):ℝ)+1)*rankUnit x + bill x d l) +
      sumFee x.width h (4*d+2+l) ≤ extras x.width x.count d l h := by
  unfold rowBill pageFee rowTime rankUnit bill limit sumFee valueFee Branched.Reduce.line extras
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

theorem planning_bound (v : OpenInput lit x U) (h : ℕ) :
    work (build lit x) ≤ extras x.width x.count (rowSet x.width lit).card U.length h := by
  obtain ⟨π,K,u,_⟩ := v.licensed
  have a := v.source.survey_bound u
  change fuel (build lit x) = (stops lit x).1 + U.length at a
  let d := (rowSet x.width lit).card
  have t : (fuel (build lit x):ℝ) ≤ (↑(4*d+2+U.length:ℕ):ℝ) :=
    Nat.cast_le.mpr (a.le.trans (Nat.add_le_add_right (stops_bound v.compact) _))
  refine (mul_le_mul_of_nonneg_right (add_le_add t (le_refl (1:ℝ)))
    (by positivity : 0 ≤ (x.width:ℝ)+1)).trans ?_
  unfold extras
  unfold d
  push_cast
  rw [← sub_nonneg]
  ring_nf
  positivity

/-! Each issued grant is covered by a measured matrix or directory expense. -/
theorem grants (v : OpenInput lit x U) {t : ℝ} {h : ℕ}
    (b : extras x.width x.count (rowSet x.width lit).card U.length h ≤ t)
    (c : Partial.charge (9/4+δ) (passOf (lit,x)).1 D ≤ t) :
    Grants δ (lit,x) U.length D h t := by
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

/-! A price depending on compressed depth and exposed coordinates. -/
def lowCharge (δ : ℝ) (n q l D : ℕ) : ℝ :=
  (((q:ℝ)+1)*(n+q+1:ℝ) + (n:ℝ)*(D:ℝ)^2) +
    4*(((l+2*q+1:ℕ):ℝ)*((logFactor n:ℝ)+1)*
      (((l+2*D+1:ℕ):ℝ)^(9/4+δ-2)*((n+2*q+1:ℕ):ℝ)))

theorem low_charge (v : OpenInput lit x U) (e : 0 < δ) (b : Shallow (lit,x) D) :
    Partial.charge (9/4+δ) (passOf (lit,x)).1 D ≤
      lowCharge δ x.width (4*(rowSet x.width lit).card+2+U.length) U.length D := by
  obtain ⟨π,K,u,_⟩ := v.licensed
  let w := (passOf (lit,x)).1.shape
  have a : w.Low D := b
  have p : w.live.card = U.length := u.live
  have r : w.width = x.width := rfl
  let q := 4*(rowSet x.width lit).card+2+U.length
  have c : w.count ≤ q := v.result.2
  have t := a.total v.sound (show 2 ≤ (9/4+δ:ℝ) by linarith)
  refine (add_le_add (le_refl (Partial.effort w D)) t).trans ?_
  unfold Partial.effort Grove.unitCharge Grove.mass Grove.breadth
  rw [p,r]
  change _ ≤ lowCharge δ x.width q U.length D
  unfold lowCharge
  gcongr

end NR53.Postorder.Split.Pages.Compressed
