import Rank2.Large.Test
import Mathlib.Data.Finset.Card

/-! Boolean array operations with elementary step counts. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large
open Run Finset
variable {W : Wire} {K α : Type} [Field K] [DecidableEq K] {w w' H H' : ℕ}
  {h : K → ℕ} {x : W K} {p : α → Code W Flag} {P : α → Prop}

theorem index_add {a b : Code W Index} {u v : ℕ}
    (ha : Meets (a.run h x) u w H) (hb : Meets (b.run h x) v w' H') :
    Meets ((Code.plus a b).run h x) (u+v) (w+w'+1) (max H H') := by
  have hh := ha.bind (f := fun i => (b.run h x).bind fun j => Run.step (i+j))
    (hb.bind (f := fun j => Run.step (u+j)) (w' := 1) (h' := 0) ⟨rfl,le_rfl,le_rfl⟩)
  rw [← Nat.add_assoc,Nat.max_zero] at hh
  exact hh

def indicator (p : Code W Flag) : Code W Index :=
  .cond p (.number 1) (.number 0)

theorem indicator_meets {q : Code W Flag} {Q : Prop} [Decidable Q]
    (hq : Tests q h x Q w H) :
    Meets ((indicator q).run h x) (if Q then 1 else 0) (w+2) H := by
  by_cases he : Q
  · simp only [he,↓reduceIte]
    exact (Code.cond_meets (p := .number 1) (q := .number 0)
      (hq.yes he) (y := 1) (w' := 1) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩).weaken
      le_rfl (by omega)
  · simp only [he,↓reduceIte]
    exact (Code.cond_meets (p := .number 1) (q := .number 0)
      (hq.no he) (y := 0) (w' := 1) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩).weaken
      le_rfl (by omega)

def tally (p : α → Code W Flag) : List α → Code W Index
  | [] => .number 0
  | i::l => .plus (indicator (p i)) (tally p l)

theorem tally_meets [DecidablePred P] (hp : ∀ i, Tests (p i) h x (P i) w H) (l : List α) :
    Meets ((tally p l).run h x) (l.map (fun i => if P i then 1 else 0)).sum
      (l.length*(w+3)+1) H := by
  induction l with
  | nil => exact ⟨rfl,by simp [tally,Code.run,step],Nat.zero_le _⟩
  | cons i l ih =>
    simp only [tally,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    exact (index_add (indicator_meets (hp i)) ih).weaken (by omega) (by omega)

def count [Fintype α] (p : α → Code W Flag) : Code W Index :=
  tally p univ.toList

theorem count_meets [DecidableEq α] [Fintype α] [DecidablePred P]
    (hp : ∀ i, Tests (p i) h x (P i) w H) :
    Meets ((count p).run h x) (univ.filter P).card (Fintype.card α*(w+3)+1) H := by
  have ht := tally_meets hp univ.toList
  rw [← List.sum_toFinset _ (nodup_toList _),toList_toFinset,
    length_toList,card_univ,← card_filter] at ht
  exact ht

def anyL (p : α → Code W Flag) : List α → Code W Flag
  | [] => .flag false
  | i::l => .cond (p i) (.flag true) (anyL p l)

theorem anyL_spec (hp : ∀ i, Tests (p i) h x (P i) w H) (l : List α) :
    Tests (anyL p l) h x (∃ i ∈ l, P i) (l.length*(w+2)+1) H := by
  induction l with
  | nil => exact ⟨false,by simp,⟨rfl,by simp [anyL,Code.run,step],Nat.zero_le _⟩⟩
  | cons i l ih =>
    simp only [List.length_cons,Nat.succ_mul,anyL,List.mem_cons,or_and_right,exists_or,
      exists_eq_left]
    by_cases he : P i
    · refine ⟨true,by simp [he],?_⟩
      refine (Code.cond_meets (p := .flag true) (q := anyL p l) ((hp i).yes he)
        (y := true) (w' := 1) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩).weaken ?_ ?_ <;> omega
    obtain ⟨f,hf,hm⟩ := ih
    refine ⟨f,by simpa [he] using hf,?_⟩
    exact (Code.cond_meets (p := .flag true) (q := anyL p l) ((hp i).no he)
      hm).weaken (by omega) (by omega)

def anyF [Fintype α] (p : α → Code W Flag) : Code W Flag := anyL p univ.toList

theorem anyF_spec [Fintype α] (hp : ∀ i, Tests (p i) h x (P i) w H) :
    Tests (anyF p) h x (∃ i, P i) (Fintype.card α*(w+2)+1) H := by
  simpa only [anyF,Finset.mem_toList,mem_univ,true_and,length_toList,card_univ] using
    anyL_spec hp univ.toList

end Rank2.Large
