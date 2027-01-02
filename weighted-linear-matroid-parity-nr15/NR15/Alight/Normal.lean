import NR15.Alight.Pocket

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Gate

open NR53 NR15.DP Finset NR15.Root.Port
variable {F : Type} [Field F] [DecidableEq F] {I : Type*}
  {R V P H U W G E : Finset ℕ} {A B C Y : Columns F}
  {x y : Col F} {k n m i j r L N Q : ℕ} {e : ℝ} {χ s : ℕ → Bool}
  {D : Factors F}
variable {b c : Board} {t : Tape} {m₀ : Mem Bool} {β : Bool}
open Run
variable {D' : Factors F} {X Y₀ Z : Type} {f : ℕ → Bool}
variable {lo hi : ℕ} {a₀ : WP.Rows} {α : ℕ → ℕ}
open WP WP.Wire WP.Wire.Expense
open WP.Atlas WP.Line
variable {u : Spec} {d : Split} {a : Tags} {p : Design u b D t d a} {sens : Sensor F X}
  {x₀ : X} {δ τ : ℝ} {w₀ : ℕ}
variable {v : Mem (Vector F)} {l : Schedule} {rt : Reply F}
  {H₀ : Finset ℕ} {T : Caps} {o : Atlas (rows b) (cols b) (axis b D)}
  {opt : Option Test}
variable {mask : Mem Bool} {a' : Tags} {r₀ : Response}
variable {w : Mem ℕ} {K : Mem ℕ} {sl : Span} {S H : Finset ℕ} {j₀ : ℕ}
  {h : ℕ}
namespace Alight
variable {f₀ : Fees} {v' : Raw F X} {rate : ℕ} {g L₀ : Mem ℕ}
  {α₀ : Buckets.Table F} {η : ℝ}

def Normal (b : Board) (w : Mem ℕ) := ∀ j, extent b ≤ j → w j = 0
theorem Normal.eq (y : Normal b w) : heads b w = cutoff b w := by
  funext j
  by_cases r : j < extent b
  · exact heads_eq r _
  rw [heads,cutoff,tab_out _ _ (le_of_not_gt r),y _ (le_of_not_gt r),
    count_eq _ (Nat.zero_le _)]
  rfl

theorem Normal.pos (y : Normal b w) :
    pos (raw f₀ b D x₀ w lo K) j k = spot b w j k := by
  change (seq b (ink b j)).2 (heads b w j - (k+1)) = _
  rw [y.eq];rfl

theorem Normal.edge (y : Normal b w) :
    (probe sens).edge (raw f₀ b D x₀ w lo K) = wire b w lo (sens.value x₀) := by
  funext j k
  change tell (raw f₀ b D x₀ w lo K) j k (read sens (raw f₀ b D x₀ w lo K) j k) = _
  unfold tell read
  rw [y.pos]
  have h₀ : index (raw f₀ b D x₀ w lo K) = cutoff b w := y.eq
  rw [h₀];rfl

def long (v : Raw F X) :=
  let n := 2*baseQ (info v)+1
  tab n (extent (board v)) (fun i => index v i+n)

theorem Normal.long (y : Normal b w) :
    Alight.long (raw f₀ b D x₀ w lo K) = length (baseQ f₀) b w := by
  change tab (2*baseQ f₀+1) (extent b) (fun i => heads b w i+(2*baseQ f₀+1)) = _
  funext j
  unfold length
  rcases lt_or_ge j (extent b) with r|r
  · rw [tab_in _ _ r,y.eq]
  rw [tab_out _ _ r,cutoff,y _ r,count_eq _ (Nat.zero_le _)]
  exact (zero_add _).symm

def scene (v : Raw F X) (hi : ℕ) :=
  Sponsor.setup (baseN (info v)) (heap (info v)) (cut v) hi (long v)
    (chosen (board v)) (strong (board v)) v

theorem quick_scene :
    Quick F (fun y : Raw F X × ℕ => extent (board y.1)) (fun y => scene y.1 y.2) := by
  let n := fun y : Raw F X × ℕ => extent (board y.1)
  have u := Quick.fixed (F:=F) n Fixed.var
  have v := u.first.thenFixed (g:=board) (by circuit)
  have t := tab_quick (F:=F) (n:=n) (z:=fun y => 2*baseQ (info y.1)+1)
    (f:=fun y => index y.1.1 y.2+(2*baseQ (info y.1.1)+1))
    (by unfold n;circuit) (by circuit) (by circuit)
  have y := (v.after quick_chosen fun _ => le_rfl).pair (v.after quick_strong fun _ => le_rfl)
  let f := fun z : (Raw F X × ℕ) × Mem ℕ × Mem Bool × Mem Bool =>
    Sponsor.setup (baseN (info z.1.1)) (heap (info z.1.1)) (cut z.1.1) z.1.2
      z.2.1 z.2.2.1 z.2.2.2 z.1.1
  exact (u.pair (t.pair y)).thenFixed (show Fixed F f by unfold f;circuit)

end Alight
end NR15.Gate
