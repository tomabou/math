import NR15.Balance.Inbox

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
open Alight
variable {w w' : Mem ℕ} {S H : Finset ℕ} {q₀ : Alight.Result} {f₀ : Fees} {θ : ℝ}


namespace RawAdds
theorem old_tip (u₁ : RawAdds b D c D') (z : Legal b D) (v : j ∈ cols b) :
    tip b D j = tip c D' j := by
  have e : Lit b D j = Lit c D' j := by
    ext i
    constructor
    · exact fun ⟨r,l⟩ => ⟨u₁.prior r,by rw [u₁.values _ v _ r.member];exact l⟩
    rintro ⟨r,l⟩
    have h := u₁.low _ r.member ((axis_mem l).2.trans (row.mp (Gate.sub _ v)).1)
    exact ⟨z.reached h,by rwa [u₁.values _ v _ h] at l⟩
  apply le_antisymm <;> by_contra! u
  · have u₀ := tip_lit (b:=b) (D:=D) (j:=j) (by exact ((Nat.zero_le _).trans_lt u))
    rw [e] at u₀
    have := lit_tip u₀;omega
  have u₀ := tip_lit (b:=c) (D:=D') (j:=j) (by exact ((Nat.zero_le _).trans_lt u))
  rw [← e] at u₀
  have := lit_tip u₀;omega
theorem passed (u₁ : RawAdds b D c D') (z : Archive b D a) : Passed c D' (extent b) a.2 := by
  intro i v h
  have l := col.mp (sites_col v)
  have w₁ := col.mpr ⟨u₁.low _ l.1 h,u₁.cut ▸ l.2⟩
  exact (z.recorded i w₁).trans (u₁.old_tip z.live w₁)

theorem archive (u₁ : RawAdds b D c D') (z : Archive b D a) (y : Complete c D' q₀) :
    Archive (keep c q₀.1) D' (expand b (keep c q₀.1) a.1,q₀.2) := by
  have r := u₁.trim z.live y.live
  exact ⟨r.live,r.extend z.saved,r.live.record (fun _ v => y.row v)⟩

theorem initial (z : Firm b D) (y : Complete b D q₀) :
    Archive (keep b q₀.1) D (marks (keep b q₀.1),q₀.2) := by
  have l := z.trim y.live
  exact ⟨l,l.old,l.record (fun _ v => y.row v)⟩
end RawAdds

namespace New
def fetch (x : Task F × Mem ℕ) (v : Mem (WP.Vector F)) :=
  (raw (billOf x.1.1.1) x.1.1.2 x.1.2.1 v (left x.1.1.2) x.1.2.2 x.2,extent x.1.1.2)
def complete (b : Board) (K : Mem ℕ) := finish b (marks b) K
theorem quick_fetch :
    Quick F (fun z : (Task F × Mem ℕ) × Mem (WP.Vector F) => extent z.1.1.1.2)
      (fun z => fetch z.1 z.2) := by
  let Y := (Task F × Mem ℕ) × Mem (WP.Vector F)
  let n := fun z : Y => extent z.1.1.1.2
  have p₀ := Quick.fixed (F:=F) n Fixed.var
  have q₀ := (p₀.first.first.first.second.pair
    (tab_quick (F:=F) (n:=n) (z:=fun _ => 0) (f:=fun v => v.2)
      (by unfold n Y;circuit) (by circuit) (by circuit))).after quick_map fun _ => le_rfl
  exact (p₀.pair q₀).thenFixed (g:=fun x => (((((billOf x.1.1.1.1.1,x.2),x.1.1.1.2.1,x.1.2),x.1.1.1.2.2,x.1.1.2),extent x.1.1.1.1.2))) (by unfold Y;circuit)

theorem quick_complete :
    Quick F (fun z : Board × Mem ℕ => extent z.1) (fun z => complete z.1 z.2) := by
  have p₀ := Quick.fixed (F:=F) (fun z : Board × Mem ℕ => extent z.1) Fixed.var
  have q₀ := p₀.first.after quick_marks fun _ => le_rfl
  exact (p₀.first.pair (q₀.pair p₀.second)).after quick_finish fun _ => le_rfl

end New

end NR15.Gate
