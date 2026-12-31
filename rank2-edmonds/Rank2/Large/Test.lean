import Rank2.Large.Flow
import Mathlib.Data.Fintype.Basic

/-! Short-circuit Boolean expressions and ordered finite scans. -/
set_option autoImplicit false
namespace Rank2.Large
open Run

variable {A B : Wire} {α : Type} {K : Type} [Field K] [DecidableEq K]
  {h : K → ℕ} {x : A K} {a b : Code A Flag} {w w' H H' : ℕ}
  {P Q : Prop}

def Tests (a : Code A Flag) (h : K → ℕ) (x : A K) (P : Prop) (w H : ℕ) :=
  ∃ f : Bool, (f = true ↔ P) ∧ Meets (a.run h x) f w H

namespace Tests

theorem yes (ha : Tests a h x P w H) (hp : P) :
    Meets (a.run h x) true w H := by
  obtain ⟨f,e,t⟩ := ha
  rwa [← e.mpr hp]

theorem no (ha : Tests a h x P w H) (hp : ¬P) :
    Meets (a.run h x) false w H := by
  obtain ⟨f,e,t⟩ := ha
  rwa [← Bool.eq_false_iff.mpr (fun h => hp (e.mp h))]

theorem iff (ha : Tests a h x P w H) (he : P ↔ Q) : Tests a h x Q w H := by
  obtain ⟨f,e,t⟩ := ha
  exact ⟨f,e.trans he,t⟩

theorem weaken (ha : Tests a h x P w H) (hw : w ≤ w') (hh : H ≤ H') :
    Tests a h x P w' H' := by
  obtain ⟨f,e,t⟩ := ha
  exact ⟨f,e,t.weaken hw hh⟩

theorem flag (P : Prop) [Decidable P] (h : K → ℕ) (x : A K) :
    Tests (.flag (decide P)) h x P 1 0 :=
  ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩

theorem le {r s : Code A Index} {i j : ℕ} (hr : Meets (r.run h x) i w H)
    (hs : Meets (s.run h x) j w' H') :
    Tests (.le r s) h x (i ≤ j) (w+w'+1) (max H H') := by
  refine ⟨decide _,decide_eq_true_iff,?_⟩
  have hu := hr.bind (f := fun a => (s.run h x).bind fun b =>
    Run.step (decide (a ≤ b))) (hs.bind (f := fun b => Run.step (decide (i ≤ b)))
      (w' := 1) (h' := 0) ⟨rfl,le_rfl,le_rfl⟩)
  rw [← Nat.add_assoc,Nat.max_zero] at hu
  exact hu

theorem num (i j : ℕ) (h : K → ℕ) (x : A K) :
    Tests (.le (.number i) (.number j)) h x (i ≤ j) 3 0 :=
  ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩

theorem zero {r : Code A Scalar} {u : K} (hr : Meets (r.run h x) u w H) :
    Tests (.isZero r) h x (u = 0) (w+1) H := by
  refine ⟨_,decide_eq_true_iff,?_⟩
  have hu := hr.bind (f := fun a => Run.step (decide (a = 0)))
    (w' := 1) (h' := 0) (b := decide (u = 0)) ⟨rfl,le_rfl,le_rfl⟩
  rw [Nat.max_zero] at hu
  exact hu

def neg (a : Code A Flag) : Code A Flag := .cond a (.flag false) (.flag true)
def both (a b : Code A Flag) : Code A Flag := .cond a b (.flag false)

theorem not (ha : Tests a h x P w H) : Tests (neg a) h x (¬P) (w+2) H := by
  by_cases hp : P
  · refine ⟨false,by simp [hp],?_⟩
    have hu := Code.cond_meets (p := .flag false) (q := .flag true) (ha.yes hp)
      (y := false) (w' := 1) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩
    rw [Nat.max_zero] at hu; exact hu
  · refine ⟨true,by simp [hp],?_⟩
    have hu := Code.cond_meets (p := .flag false) (q := .flag true) (ha.no hp)
      (y := true) (w' := 1) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩
    rw [Nat.max_zero] at hu; exact hu

theorem and (ha : Tests a h x P w H) (hb : Tests b h x Q w' H') :
    Tests (both a b) h x (P ∧ Q) (w+w'+2) (max H H') := by
  by_cases hp : P
  · obtain ⟨f,hf,hm⟩ := hb
    refine ⟨f,by simpa [hp] using hf,?_⟩
    exact (Code.cond_meets (p := b) (q := .flag false) (ha.yes hp) hm).weaken
      (by omega) le_rfl
  · refine ⟨false,by simp [hp],?_⟩
    refine (Code.cond_meets (p := b) (q := .flag false) (ha.no hp) (y := false)
      (w' := 1) (b' := 0) ⟨rfl,le_rfl,le_rfl⟩).weaken ?_ ?_ <;> omega

end Tests

namespace Flow

def seek (p : α → Code A Flag) : List α → Flow A A (Option α)
  | [] => ret none
  | i::s => test (p i) (ret (some i)) (seek p s)

def Hit (P : α → Prop) (r : Option α) : Prop := match r with
  | none => ∀ i, ¬P i
  | some i => P i

theorem seek_spec {p : α → Code A Flag} {P : α → Prop}
    (hp : ∀ i, Tests (p i) h x (P i) w H) (s : List α) :
    ∃ r, Hit (fun i => i ∈ s ∧ P i) r ∧
      Holds (seek p s) h x x r (s.length * (w+1)) H := by
  induction s with
  | nil => exact ⟨none,fun _ hi => List.not_mem_nil hi.1,
      (ret_spec (none : Option α) h x).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | cons i s ih =>
    rw [seek, List.length_cons,Nat.succ_mul]
    by_cases he : P i
    · refine ⟨some i,⟨List.mem_cons_self,he⟩,?_⟩
      exact (test_yes (q := seek p s) ((hp i).yes he) (ret_spec (some i) h x)).weaken
        (by omega) (by omega)
    obtain ⟨r,hr,hw⟩ := ih
    refine ⟨r,?_,(test_no (p := ret (some i)) ((hp i).no he) hw).weaken
      (by omega) (by omega)⟩
    cases r with
    | none =>
      intro j hj
      rcases List.mem_cons.mp hj.1 with rfl|hu
      · exact he hj.2
      · exact hr _ ⟨hu,hj.2⟩
    | some j => exact ⟨List.mem_cons_of_mem _ hr.1,hr.2⟩

noncomputable def scan [Fintype α] (p : α → Code A Flag) :=
  seek p Finset.univ.toList

theorem scan_spec [Fintype α] {p : α → Code A Flag} {P : α → Prop}
    (hp : ∀ i, Tests (p i) h x (P i) w H) :
    ∃ r, Hit P r ∧ Holds (scan p) h x x r (Fintype.card α * (w+1)) H := by
  obtain ⟨r,hr,hw⟩ := seek_spec hp Finset.univ.toList
  simp only [Finset.mem_toList, Finset.mem_univ,true_and,
    Finset.length_toList, Finset.card_univ] at hr hw
  exact ⟨r,hr,hw⟩

end Flow
end Rank2.Large
