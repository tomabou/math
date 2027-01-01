import FastLDMI.Core.Batch
import FastLDMI.ScalingFinal

/-!
# The physical meaning of the current origin

Every solution and every unused terminal of a digit is interpreted in
the matrix at the start of the digit. The proof compares with arbitrary
realizations in that matrix, not just solutions found during the run.
-/
open Finset LDMI LDMI.Check
open scoped symmDiff

namespace FastLDMI.Chart
open Scaling
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
  {A B : Mat (Axes T I) K} {S U : Chart T I K} {t u : Finset T} {d e o : Finset I}
  {L : CutList T} {a : ℕ} {w b : I → ℤ} {D : Data T I} {c : Cap} {r : Report}

def Origin (S : Chart T I K) (A : Mat (Axes T I) K) (o : Finset I) : Prop :=
  Alt S.mat ∧ ∀ v f, S.valid v f ↔ v ⊆ S.live ∧
    Reg A (axes ((univ \ S.live) ∪ v) (o ∆ f))

def Signed (S : Chart T I K) (w : I → ℤ) (o : Finset I) :=
  S.fee = change o w

theorem origin_start (alt : Alt A) (w : I → ℤ) (lambda : T → ℤ) :
    (Chart.mk A univ w lambda).Origin A ∅ := by
  refine ⟨alt,?_⟩
  intro v f
  simp [valid, show (∅ : Finset I) ∆ f = f by ext; grind]

omit [Fintype I] [DecidableEq T] [Field K] in
theorem signed_start (A : Mat (Axes T I) K) (w : I → ℤ) (lambda : T → ℤ) :
    (Chart.mk A univ w lambda).Signed w ∅ := by
  unfold Signed; funext i; simp [change]

theorem Origin.member (h : S.Origin A o) : Reg A (axes (univ \ S.live) o) := by
  have e := ((h.2 _ _).mp S.tight_empty.1).2
  simpa [show o ∆ ∅ = o by ext; grind] using e

theorem Origin.against (h : S.Origin A o) (ok : Complete A e) :
    S.valid S.live (o ∆ e) := by
  rw [h.2,xor_cancel,sdiff_union_of_subset (subset_univ _)]
  exact ⟨Subset.rfl,ok⟩

theorem Origin.move (h : S.Origin A o) (δ : T → ℤ) : (S.priceUp δ).Origin A o := h

theorem Origin.step (h : S.Origin A o) (st : S.Step t d B) (a : ℕ) :
    (S.forward B t d a).Origin A (o ∆ d) := by
  refine ⟨st.newAlt,?_⟩
  intro v f
  have sub := st.chosen.1.1
  have eq : (univ \ (S.live \ t)) ∪ v = (univ \ S.live) ∪ (t ∪ v) := by ext; grind
  rw [st.next_valid,h.2,symmDiff_assoc]
  change _ ↔ v ⊆ S.live \ t ∧ Reg A (axes ((univ \ (S.live \ t)) ∪ v) (o ∆ (d ∆ f)))
  rw [eq,← and_assoc]
  exact and_congr_left' (by grind)

omit [Fintype T] [Fintype I] [DecidableEq T] [Field K] in
theorem Signed.gap (h : S.Signed w o) (v : Finset T) (f : Finset I) :
    S.gap v f = total w (o ∆ f) - total w o - ∑ i ∈ v, S.price i := by
  rw [Chart.gap, show S.fee = _ from h,sum_change]
  rfl

theorem Origin.competitor (h : S.Origin A o) (sign : S.Signed w o)
    (lo : S.lower L) (ok : Complete A e) :
    total w o + (∑ i ∈ S.live, S.price i) + CutList.tax L S.live ≤ total w e := by
  have b := lo _ _ (h.against ok)
  rw [sign.gap,xor_cancel] at b
  omega

theorem Origin.optimal (h : S.Origin A o) (sign : S.Signed w o)
    (lo : S.lower L) (done : S.live = ∅) : Minimum (Complete A) w o := by
  refine ⟨by simpa [Complete,done] using h.member,?_⟩
  intro f hf
  simpa [done] using h.competitor sign lo hf


omit [Fintype T] [Fintype I] [Field K] in
theorem Signed.step (sign : S.Signed w o) (B : Mat (Axes T I) K) (t : Finset T)
    (d : Finset I) : (S.forward B t d 0).Signed w (o ∆ d) := by
  unfold Signed at *
  funext i
  simp only [forward,sign,change,mem_symmDiff]
  by_cases ho : i ∈ o <;> by_cases hd : i ∈ d <;> simp [ho,hd]

def Seen (s : I → Mark) (o : Finset I) : Prop :=
  ∀ i, (s i).seen = some (Bits.flag o i)

def record (s : I → Mark) (o : Finset I) (i : I) : Mark :=
  (s i).update (Bits.flag o i)

omit [Fintype I] in
theorem seen_record (s : I → Mark) (o : Finset I) : Seen (record s o) o :=
  fun _ => Mark.seen_update _ _

variable {s : I → Mark}

omit [Fintype I] in
theorem mark_change (seen : Seen s o) (b : I → ℤ) (i : I) (d : Finset I) :
    change (o ∆ d) (marked b (fun j => (record s (o ∆ d) j).z)) i =
      change d (change o (marked b (fun j => (s j).z))) i + if i ∈ d then 4 else 0 := by
  have e := Mark.flip_update (s i) (Bits.flag (o ∆ d) i) (b i)
  simp only [Mark.flipCost,Mark.fresh,seen i,Bits.flag,mem_symmDiff,decide_eq_true_eq] at e
  simp only [record,marked,change,Bits.flag,mem_symmDiff]
  by_cases ho : i ∈ o <;> by_cases hd : i ∈ d <;> simp [ho,hd] at e ⊢ <;> exact e

omit [Fintype T] [Fintype I] [Field K] in
theorem Signed.mark (sign : S.Signed (marked b (fun i => (s i).z)) o) (seen : Seen s o)
    (B : Mat (Axes T I) K) (t : Finset T) (d : Finset I) :
    (S.forward B t d 4).Signed (marked b (fun i => (record s (o ∆ d) i).z)) (o ∆ d) := by
  unfold Signed at *
  funext i
  rw [mark_change seen]
  simp [forward,sign]

theorem Batch.origin (tr : Batch D S c U r) (four : D.charge = 4)
    (h : S.Origin A o) (sign : S.Signed (marked b (fun i => (s i).z)) o) (seen : Seen s o) :
    ∃ o', ∃ (s' : I → Mark), U.Origin A o' ∧ U.Signed (marked b (fun i => (s' i).z)) o' ∧ Seen s' o' := by
  induction tr generalizing o s with
  | finish | failed => exact ⟨_,_,h,sign,seen⟩
  | @more Q V q v f B g z step _ _ _ _ _ _ ih =>
    apply ih (h.step step _) _ (seen_record s (o ∆ f))
    rw [four]
    exact sign.mark seen _ _ _

end FastLDMI.Chart
