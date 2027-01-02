import NR53.FlexBlocks
import NR53.Argmax

/-! Linear cost of building all flags from the representative array. Each iteration visits one coordinate and updates only its representative's summary. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Held.Online.Flex
open Finset Sweep
open Windows.Pending (span)
variable {F X : Type} [Field F] [DecidableEq F]
  {n m k i j h r s t w l : ℕ} {B A : Grid F}
  {b o : Bool} {z y : Frame F} {d e : Offset F} {v : F} {q : Command F}
  {p u : Mem ℕ} {g : Mem Bool} {a : Ray F}

variable {I : Type*} {T : I → ℝ} {x : I → X}
  {m₁ n₁ : X → ℕ} {a₁ : X → Mem ℕ} {s₁ : X → Summary}

theorem fixed_record {j : X → ℕ} (v : Fixed F m₁) (b : Fixed F a₁) (e : Fixed F j) (q : Fixed F s₁) :
    Fixed F (fun y => record (m₁ y) (a₁ y) (j y) (s₁ y)) := by
  have r := b.get e
  have l := q.get r
  exact q.put r ((l.fst.inc (.num 1)).pair
    ((l.snd.fst.inc (Fixed.by_test (e.lt v) (.num 1) (.num 0))).pair
      (Fixed.by_test (e.eq r) l.snd.snd e)))

theorem paid_counts (m : Fixed F m₁) (n : Fixed F n₁) (b : Fixed F a₁)
    (x : I → X) (v : Budget T) (u : ∀ i, (n₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => tally (m₁ (x i)) (a₁ (x i)) (n₁ (x i))) T := by
  have e := Fixed.var (F:=F) (X:=(X × ℕ) × Summary)
  have h := Fixed.num (F:=F) (X:=X) 0
  exact n.payScan (h.pair (h.pair h)).empty (fixed_record (e.fst.fst.seq m)
    (e.fst.fst.seq b) e.fst.snd e.snd) x v u

theorem paid_flags (n : Fixed F n₁) (b : Fixed F a₁) (s : Fixed F s₁)
    (x : I → X) (v : Budget T) (u : ∀ i, (n₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => flags (n₁ (x i)) (a₁ (x i)) (s₁ (x i))) T := by
  have e := Fixed.var (F:=F) (X:=X × ℕ)
  exact n.payTab (.bit false)
    ((Fixed.num 2).lt ((e.fst.seq s).get ((e.fst.seq b).get e.snd)).fst) x v u

theorem paid_survey (m : Fixed F m₁) (n : Fixed F n₁) (b : Fixed F a₁)
    (x : I → X) (v : Budget T) (u : ∀ i, (n₁ (x i):ℝ) ≤ T i) :
    Paid F x (fun i => flags (n₁ (x i)) (a₁ (x i)) (tally (m₁ (x i)) (a₁ (x i)) (n₁ (x i)))) T := by
  have y := Fixed.var (F:=F) (X:=X × Summary)
  exact (Paid.input.pair (paid_counts m n b x v u)).seq
    (paid_flags (y.fst.seq n) (y.fst.seq b) y.snd _ v u)

end NR53.Held.Online.Flex
