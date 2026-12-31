import Rank2.Large.Order
import Rank2.Large.SetOps
import Rank2.Large.Ordinal
import Rank2.Large.Walk

/-! A root test scans all slots for the numerical name of its label.
After a successful exchange, overwrite the affected cells in order
and decode the resulting owner table by comparisons. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Paint
open Run Flow Finset Keys
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I] [Online.Address I]
  [DecidableEq E] [Fintype E] [Online.Address E] [Online.Numbered E] {n N : ℕ} {W : Wire}

def Ready (S D : Finset E) (o : Owner n I E) (x : E) :=
  x ∈ S ∧ x ∉ D ∧ ¬Held o x

def screen (S D : Finset E) (o : Owner n I E) (x : E) : Flow W W Bool :=
  test (.seq (PutMask.setup S D) (PutMask.omitted x))
    ((scanAll (fun j => eqCode (.number (Online.Numbered.serial (o j))) (.number (Online.Numbered.serial (some x))))).bind fun r => record r r.isNone)
    (ret false)

omit [DecidableEq I] in
theorem screen_spec (h : K → ℕ) (u : W K) (S D : Finset E) (o : Owner n I E) (x : E)
    (hj : Fintype.card (Slot n I) ≤ N) (he' : Fintype.card E ≤ N) :
    ∃ f : Bool, (f = true ↔ Ready S D o x) ∧ Holds (screen S D o x) h u u f (21*N+10) 0 := by
  have hp : Tests (.seq (PutMask.setup S D) (PutMask.omitted x)) h u (x ∈ S ∧ x ∉ D)
      (Fintype.card E*12+8) 0 := by
    obtain ⟨f,hf,hw⟩ := (PutMask.omitted_ok S D h x).iff Finset.mem_sdiff
    exact ⟨f,hf,Code.seq_meets (PutMask.setup_ok S D h u) hw⟩
  by_cases he : x ∈ S ∧ x ∉ D
  · obtain ⟨r,hr,hw⟩ := scanAll_spec (fun j =>
      (eqCode_spec (number_spec h u (Online.Numbered.serial (o j))) (number_spec h u (Online.Numbered.serial (some x)))).iff
        (Online.Numbered.serial_eq _ _))
    refine ⟨r.isNone,?_,?_⟩
    · unfold Ready
      cases r with
      | none =>
        have hx : ¬Held o x := by rintro ⟨i,hi⟩; exact hr i hi
        simp [he.1,he.2,hx]
      | some j =>
        have hx : Held o x := ⟨j,hr⟩
        simp [hx]
    · exact Holds.weaken (test_yes (hp.yes he) (Holds.bind hw (record_spec h u r _)))
        (by omega) le_rfl
  · refine ⟨false,?_,?_⟩
    · simp only [Bool.false_eq_true,false_iff]
      exact fun hx => he ⟨hx.1,hx.2.1⟩
    · exact Holds.weaken (test_no (hp.no he) (ret_spec false h u)) (by omega) le_rfl

def encode (o : Owner n I E) : Slot n I → ℕ := fun j => Online.Numbered.serial (o j)

def roster (o : Owner n I E) : Code W (Table (Slot n I) Index) :=
  .tab fun j => .number (Online.Numbered.serial (o j))

def change : Route n I E → Code (Table (Slot n I) Index) (Table (Slot n I) Index)
  | [] => .arg
  | (x,j)::t => .seq (.write .arg (.addr j) (.number (Online.Numbered.serial (some x)))) (change t)

omit [DecidableEq E] [Online.Address I] [Online.Address E] [Fintype E] in
theorem change_spec (h : K → ℕ) (o : Owner n I E) (r : Route n I E) :
    Meets ((change r).run h (encode o)) (encode (place o r)) (r.length*3) 0 := by
  induction r generalizing o with
  | nil => exact ⟨rfl,le_rfl,le_rfl⟩
  | cons a r ih =>
    obtain ⟨x,j⟩ := a
    have hw : Meets ((Code.write .arg (.addr j) (.number (Online.Numbered.serial (some x)))
        : Code (Table (Slot n I) Index) _).run h (encode o)) (encode (enter o j x))
        3 0 := by
      refine ⟨?_,le_rfl,le_rfl⟩
      change Function.update (encode o) j (Online.Numbered.serial (some x)) = _
      funext i
      by_cases he : i = j
      · simp [encode,enter,he]
      · simp [encode,enter,he]
    rw [change,place,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Code.seq_meets hw (ih _)

def exchange (o : Owner n I E) (r : Route n I E) : Flow W W (Owner n I E) :=
  ((readLabels (Slot n I) (digits (Fintype.card E))).runOn
    (.seq (roster o) (change r))).map (fun a j => Online.Numbered.name E (a j))

omit [DecidableEq E] [Online.Address E] in
theorem roster_spec (h : K → ℕ) (u : W K) (o : Owner n I E) (r : Route n I E)
    (hj : Fintype.card (Slot n I) ≤ N) (he : Fintype.card E ≤ N) :
    Holds (exchange o r) h u u (place o r)
      (3*N+r.length*3+N*(digits N*3+3)) 0 := by
  have hp : Meets ((roster o).run h u) (encode o) (Fintype.card (Slot n I) * (1+2)) 0 :=
    Code.tab_meets (fun _ => ⟨rfl,le_rfl,le_rfl⟩)
  have hm := Code.seq_meets hp (change_spec h o r)
  have hb : ∀ j, encode (place o r) j < 2^digits (Fintype.card E) :=
    fun j => (Online.Numbered.serial_bound _).trans_lt (digits_bound _)
  have ht := ((readLabels_ok h hb hj).runOn hm).map (fun a j => Online.Numbered.name E (a j))
  have hi : (fun j => Online.Numbered.name E (encode (place o r) j)) = place o r := funext fun j => Online.Numbered.name_serial _
  rw [hi] at ht
  exact ht.weaken (Nat.add_le_add (by omega)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_right _ (digits_mono he)) _))) le_rfl

end Rank2.Large.Paint
