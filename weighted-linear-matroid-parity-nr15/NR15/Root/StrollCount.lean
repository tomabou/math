import NR15.Root.StrollPast

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Stroll
open NR53 NR15.Run NR15.Root.Hollow NR15.Root.Fieldwork Finset NR15.Root.Flag
open NR15.Root.Index (Job)
open NR15.Root.DNS NR15.Root.DNS.Spine NR15.Root.DNS.RangeCheck NR15.DP NR53.Skew Matrix Module Schur
open Cargo Marks
open Display Pile
variable {F I : Type} [Field F] [DecidableEq F] [Fintype I] [DecidableEq I]
    {K : Matrix I I F} {S U W Q : Finset I} {h : I → I} {χ : I → Bool} {ι ρ : I → ℕ}
    {x y : I} {f : I → F} {L : Flag.Sequence I F}
    {A : Flag.Inventory F} {j₀ : Flag.Label F} {q : Section I F}
    {m n i j X r b t : ℕ} {ε : ℝ} {s s₀ : Stack}
    {wire : Wires.Flagged F} {own values : Mem ℕ} {paint : Mem Bool} {control : Mem F}
    {D : Port.Factors F} {J : Job F (TF.Request F) (Loom.Package F)} {l : List I}

variable {v : Desk F} {s₁ : Stack} {δ : 0 < ε} 

variable {B C : Gate.Board} {Y Y' : Display.Cards F} {z z' : Carrier.Notes F}
    {places : ℕ → Gate.Place} {G H : Finset ℕ}
open Hall Carrier

variable {N r₀ p₀ q₀ p₁ q₁ p₂ q₂ : ℕ} {D₁ : Gate.Board}
    {permit : ℕ → Finset I → Prop}
    {R V H₀ R' V' H' G' : Finset ℕ}
    {e e' : ℕ → Role I F} {g g' : ℕ → ℕ} {d : Deck}

variable {c c' c'' : Canvas F}


variable {a₀ a₁ a₂ : Gate.Tape} {δ₁ : Gate.Verdict} {mask : Mem Bool}

variable {d₀ d₁ d₂ : Diary F} {ends : Bool → I} {k : ℕ}

open Marks
variable {P P' : Finset ℕ}

def counts (s : Stack) (own : Mem ℕ) (n : ℕ) :=
  scan (fun _ => 0) (fun i a => let k := own (s.2 i);store a k (a k + 1)) n

theorem count_at (s : Stack) (own : Mem ℕ) (n i : ℕ) :
    counts s own n i = ((range n).filter fun j => own (s.2 j) = i).card := by
  induction n with
  | zero => simp [counts,scan]
  | succ n ih =>
    change store (counts s own n) (own (s.2 n)) (counts s own n (own (s.2 n))+1) i = _
    rw [range_add_one,filter_insert]
    by_cases h : own (s.2 n) = i
    · rw [h,store_same,ih,ite_eq_left rfl,card_insert_of_notMem (by simp)]
    rw [ite_eq_right h,store_other _ _ (Ne.symm h),ih]

theorem quick_counts :
    Quick F (fun x : Stack × Mem ℕ => x.1.1) (fun x => counts x.1 x.2 x.1.1) := by
  let step := fun y : ((Stack × Mem ℕ) × ℕ) × Mem ℕ =>
    let i := y.1.1.2 (y.1.1.1.2 y.1.2)
    store y.2 i (y.2 i + 1)
  exact Quick.loop (n:=fun x : Stack × Mem ℕ => x.1.1) (b:=fun x : Stack × Mem ℕ => x.1.1) (F:=F) (s:=fun x k => counts x.1 x.2 k) (r:=step)
    (by circuit) (Quick.fixed _ (by circuit)) (d:=fun _ => 0) (Quick.fixed _ (by unfold step;circuit))
    (fun _ _ _ => rfl) (fun _ => by simp)

end NR15.Root.Stroll
