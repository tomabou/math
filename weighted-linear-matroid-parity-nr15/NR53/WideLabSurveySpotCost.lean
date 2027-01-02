import NR53.PageSpotTape
import NR53.WideLabSurveySparseBare
import NR53.PageSpotCost

/-! Run compression for an exposed postorder with general leaves. -/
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

theorem survey_paid_spots (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) :
    Paid F (fun i => source (a i)) (fun i => spots (a i))
      (fun i => emission (a i) (Z i).length) := by
  let t := fun i => draft (bare (a i).2) (update (a i).1 (a i).2)
  let b := fun i => emission (a i) (Z i).length
  have q : Paid F (fun i => source (a i)) t b :=
    (paid_draft _).mono (fun _ => assembling_le ..)
  refine q.seq ((paid_guide t).mono (fun i => ?_))
  unfold cellTime t length seekTime b emission bill limit
  dsimp only [draft,bare]
  rw [Nat.cast_mul]
  have m := (w i).result.2
  refine le_trans ?_ (le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity)))
  gcongr

/-! Run compression for an exposed postorder with general leaves. -/
section
open Contacts.Remap

theorem survey_blocks {y : Postorder.Job F} {lit : Mem Bool} {U : List (Fin y.width)}
    (h : Pages.OpenInput lit y U) :
    Runs.Blocks y.count (fun o => (y.newFlags o).1) (Pages.update lit y).1 := by
  let z := Pages.update lit y
  have w := h.result.1
  have q := w.partition
  refine ⟨q.zero,q.last.trans h.source.last,?_,?_⟩
  · intro k b
    rw [(q.walk _ b).add];omega
  intro k b o s t
  have y₀ : cut z.1 (k+1) = cut z.1 k + (len z.1 k + 1) := (q.walk _ b).add
  change cut z.1 k ≤ o at s
  change o < cut z.1 (k+1) at t
  have l (a) (r : a ≤ len z.1 k) := w.correct.pin k b a r
  have v := l (o - cut z.1 k) (by omega)
  rw [Nat.add_sub_of_le s] at v
  have u := l _ (le_refl _)
  have m : Runs.tip z.1 k = cut z.1 k + len z.1 k := by unfold Runs.tip;omega
  change (y.newFlags o).1 = (y.newFlags (Runs.tip z.1 k)).1
  rw [m]
  exact v.symm.trans u

theorem survey_assigned (v : OpenInput lit x U) (b : k < (update lit x).1.1)
    (q : cut (update lit x).1 k ≤ o) (h : o < cut (update lit x).1 (k+1)) :
    assign (update lit x).1 x.count o = k := by
  let z := update lit x
  have g := survey_blocks v
  have y := h.trans_le (g.upper b)
  have d := v.result.1.partition
  rw [has_index z.1 y.le]
  obtain ⟨a,t,u⟩ := locate d (y.trans_eq g.last.symm)
  apply le_antisymm
  · by_contra! e
    exact h.not_ge ((g.mono e a.le).trans t)
  by_contra! e
  exact u.not_ge ((g.mono e b.le).trans q)

theorem survey_correct_spots (v : OpenInput lit x U) :
    Tracks x.refreshed (update lit x).1 (spots (lit,x)) := by
  intro k b o q h i a e l
  have g := survey_assigned v b q h
  have y := h.trans_le ((survey_blocks v).upper b)
  let z := draft x (update lit x)
  have t : pin z o = (x.newFlags o).1 := congrArg Prod.fst (survey_decoded_at v y)
  have m : readCell z o i = x.newCols o i := survey_read_at v y ⟨i,a⟩
  have j := survey_exact_cover v o y i (show i ≠ pin z o from t.symm ▸ e)
    (show readCell z o i ≠ 0 by rw [m];exact l)
  have r : z.2.2.2 o = k := g
  change guide z (k*z.1.width+i) = o
  rw [guide_read z b a,← r]
  exact j.2

end

/-! Run compression for an exposed postorder with general leaves. -/
section
open Phys.Reader.Collect.Balance

theorem survey_guide_final (e : 0 < δ) (a : ι → Operand F) (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i)) :
    Paid F (fun i => readyData (a i) (S i))
      (fun i => spots (a i))
      (fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length) := by
  let D := fun i => readyData (a i) (S i)
  let B := fun i => finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length
  have q := Paid.input (F:=F) (a:=D) (T:=B)
  have k := q.fst.fst
  have r := q.fst.seq ((paid_ranks (fun i => bareRank (ranks (a i).1 (a i).2))
    (fun i => bare_ranks _ (survey_ranking_valid (w i)))).mono
    (fun i => (survey_package (w i) e).2.1))
  have r := r.congr (fun i => bare_bids (ranks (a i).1 (a i).2))
  let E := fun i => minimal (a i).1 (a i).2 (S i)
  have y : Paid F D E B :=
    (q.fst.snd.fst.pair (q.snd.fst.pair (k.fst.snd.fst.snd.pair (q.snd.snd.pair r)))).pair
      (k.snd.fst.pair k.snd.snd.snd)
  have m (i) : ((access F).job (assemble (E i))).shape.Sound := by
    unfold E
    rw [survey_same_job (w i) (g i)]
    exact (w i).sound
  have j := y.seq (((elementary F).paid_compute e E m).mono (fun i => (survey_package (w i) e).1))
  have b := j.congr (fun i => survey_same_compute (w i) (g i))
  exact (k.pair b).seq ((survey_paid_spots a Z w).mono (fun i => (survey_package (w i) e).2.2))

theorem survey_guide_from_sums {Y : Type} {y : ι → Y} (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (S : ι → Book F)
    (g : ∀ i, RightSums (a i).1 (a i).2 (S i))
    (u : Paid F y (fun i => thin (a i)) T) (v : Paid F (fun i => (y i,packetStart (a i))) S T)
    (h : ∀ i, directoryFee δ (a i) (Z i).length ≤ T i) :
    Paid F y (fun i => spots (a i)) T := by
  have g₁ (i) : 0 ≤ planBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length :=
    (zero_le_one.trans (row_budget ..)).trans (survey_plan_bounds (w i) e).1
  have g₂ (i) : 0 ≤ finalBill δ (a i).2 (rowSet (a i).2.width (a i).1).card (Z i).length := by
    apply le_trans _ (survey_package (w i) e).2.2
    exact zero_le_one.trans (bill_budget ..)
  have t := u.seq ((survey_paid_layout e a Z w).mono (fun i =>
    (le_add_of_nonneg_right (g₂ i)).trans (h i)))
  have b := (Paid.input.pair t).seq v
  exact (t.fst.pair (t.snd.pair b)).seq ((survey_guide_final e a Z w S g).mono (fun i =>
    (le_add_of_nonneg_left (g₁ i)).trans (h i)))

theorem survey_guide_from_piles (e : 0 < δ) (a : ι → Operand F)
    (Z : ∀ i, List (Fin (a i).2.width))
    (w : ∀ i, OpenInput (a i).1 (a i).2 (Z i)) (M : ι → Mem (Pile F)) (h : ι → ℕ)
    (g : ∀ i, Uses (a i).2.width (a i).2.1 (M i))
    (r : ∀ i, Bounded (M i) (a i).2.width (h i)) :
    Paid F (fun i => (thin (a i),M i))
      (fun i => spots (a i))
      (fun i => archiveBill δ (a i) (Z i).length (h i)) := by
  let b := fun i => packetStart (a i)
  refine survey_guide_from_sums e a Z w (fun i => samples (M i) (b i))
    (fun i => survey_right_samples (w i) (g i)) Paid.input.fst ?_ (fun i => (survey_fit_bill (w i) e (h i)).1)
  exact (Paid.input.fst.snd.pair Paid.input.snd).seq
    ((paid_samples (fun i => (M i,b i)) h r).mono (fun i => (survey_fit_bill (w i) e (h i)).2))

end

end NR53.Postorder.Split.Pages.Compressed
