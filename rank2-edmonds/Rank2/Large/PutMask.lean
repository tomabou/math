import Rank2.Large.Tally
import Rank2.Large.Gather

/-! Sparse lists that have already been collected are converted to
bitmaps by clearing an array and writing at the named cells. The
registers and the row labels are then read from the generated masks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.PutMask
open Finset Run Code Flow
variable {W : Wire} {I K : Type} [Fintype I] [DecidableEq I]
  [Field K] [DecidableEq K] {h : K → ℕ} {x : W K} {S : Finset I}

abbrev Map (I : Type) := Table I Flag

def bits (S : Finset I) : I → Bool := fun i => decide (i ∈ S)

def writeAll : List I → Code W (Map I)
  | [] => .tab (fun _ => .flag false)
  | i::l => .write (writeAll l) (.addr i) (.flag true)

theorem writeAll_ok (l : List I) (h : K → ℕ) (x : W K) :
    Meets ((writeAll l).run h x) (bits l.toFinset) (Fintype.card I*3+l.length*3) 0 := by
  induction l with
  | nil =>
    simp only [writeAll,List.toFinset_nil,List.length_nil]
    have he : bits (∅ : Finset I) = fun _ => false := by ext; simp [bits]
    rw [he]
    exact Code.tab_meets (w := 1) fun _ => ⟨rfl,le_rfl,le_rfl⟩
  | cons i l ih =>
    have he : bits (i::l).toFinset = Function.update (bits l.toFinset) i true := by
      ext j
      by_cases he : j = i
      · subst j; simp [bits]
      · simp [bits,he]
    rw [he,writeAll,List.length_cons,Nat.succ_mul,← Nat.add_assoc]
    simpa only [Code.run,Run.bind_val,Run.bind_work,Run.bind_peak,Run.step,Meets,
      ih.1,Nat.max_zero,true_and,Nat.add_assoc] using
      And.intro (Nat.add_le_add_right ih.2.1 3) ih.2.2

def build (S : Finset I) : Code W (Map I) := writeAll S.toList

theorem build_ok (S : Finset I) (h : K → ℕ) (x : W K) :
    Meets ((build S).run h x) (bits S) (Fintype.card I*6) 0 := by
  have hh := writeAll_ok S.toList h x
  rw [length_toList,toList_toFinset] at hh
  exact hh.weaken (by have := card_le_univ S;omega) le_rfl

theorem read_ok {p : Code W (Map I)} (hp : Meets (p.run h x) (bits S) 0 0) (i : I) :
    Tests (p.atIdx i) h x (i ∈ S) 2 0 :=
  ⟨_,decide_eq_true_iff,atIdx_meets i hp⟩

def extract (p : Code W (Map I)) : Flow W W (Finset I) :=
  (Flow.collect (p.atIdx)).map List.toFinset

theorem extract_ok {p : Code W (Map I)} (hp : Meets (p.run h x) (bits S) 0 0) :
    Holds (extract p) h x x S (Fintype.card I*4) 0 := by
  have hh := (Flow.collect_spec (read_ok hp)).map List.toFinset
  rw [order_finset] at hh
  exact hh

theorem decide_ok {p : Code W Flag} {P : Prop} [Decidable P] {w : ℕ}
    (hp : Tests p h x P w 0) : Meets (p.run h x) (decide P) w 0 := by
  by_cases he : P
  · rw [decide_eq_true he]; exact hp.yes he
  · rw [decide_eq_false he]; exact hp.no he

end Rank2.Large.PutMask
