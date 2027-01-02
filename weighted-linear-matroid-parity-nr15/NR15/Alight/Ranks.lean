import NR15.Alight.Span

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

def eligibleRow (b : Board) (β : Bool) (i : ℕ) :=
  active b i && (β || hue b i)
def ranks (b : Board) (β : Bool) : ℕ → Mem ℕ
  | 0 => fun _ => 0
  | n+1 =>
    let r := ranks b β n
    store r (n+1) (if eligibleRow b β n then r n+1 else r n)

theorem count_clamp (b : Board) (j : ℕ) (β : Bool) :
    countAt b (min j (extent b)) β = countAt b j β := by
  unfold countAt
  congr 1
  ext i
  rw [section_iff,section_iff,lt_min_iff]
  exact ⟨fun g => ⟨g.1,g.2.1.1,g.2.2⟩,fun y => ⟨y.1,⟨y.2.1,(row.mp y.1).1⟩,y.2.2⟩⟩

theorem count_eq (j : ℕ) (g : j ≤ extent b) (β : Bool) :
    countAt b j β = (extract (eligibleRow b β) j).1 := by
  refine (extract_spec ?_).card
  intro i
  simp only [section_iff,row,eligibleRow,Bool.and_eq_true,Bool.or_eq_true]
  exact ⟨fun z => ⟨z.2.1,z.1.2,z.2.2⟩,fun z => ⟨⟨z.1.trans_le g,z.2.1⟩,z.1,z.2.2⟩⟩

theorem ranks_eq (j : ℕ) (v : j ≤ n) (g : n ≤ extent b) :
    ranks b β n j = countAt b j β := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by omega
    subst j;rw [count_eq _ g];rfl
  | succ n ih =>
    have m := Nat.le_of_succ_le g
    rw [ranks]
    rcases v.eq_or_lt with f|f
    · subst j;rw [store_same,ih _ le_rfl m,count_eq _ m,count_eq _ g,extract]
      split <;> rfl
    rw [store_other _ _ f.ne]
    exact ih _ (Nat.le_of_lt_succ f) m

def ledgers (b : Board) := (ranks b true (extent b),ranks b false (extent b))
def entry (v : Mem ℕ × Mem ℕ) (β : Bool) (i : ℕ) := if β then v.1 i else v.2 i
def heads (b : Board) (w : Mem ℕ) :=
  tab 0 (extent b) (fun i => entry (ledgers b) (ink b i) (min (w i) (extent b)))

theorem heads_eq (y : i < extent b) (w : Mem ℕ) : heads b w i = cutoff b w i := by
  rw [heads,tab_in _ _ y,entry,ledgers,cutoff]
  cases ink b i <;> dsimp <;>
    rw [ranks_eq _ (min_le_right ..) le_rfl,count_clamp]

theorem quick_ranks (β : Bool) :
    Quick F extent (fun b => ranks b β (extent b)) := by
  refine Quick.loop (n:=extent) (s:=fun b => ranks b β) (d:=fun _ => 0)
    (r:=fun v => store v.2 (v.1.2+1)
      (if eligibleRow v.1.1 β v.1.2 then v.2 v.1.2+1 else v.2 v.1.2))
    (by circuit) (Quick.fixed _ ?_) (Quick.fixed _ (by cases β <;> circuit))
    (fun _ _ _ => rfl) (by simp)
  simp only [ranks];circuit

theorem quick_heads :
    Quick F (fun v : Board × Mem ℕ => extent v.1) (fun v => heads v.1 v.2) := by
  have z := Quick.fixed (F:=F) (fun v : Board × Mem ℕ => extent v.1) Fixed.var
  have d := z.first.after ((quick_ranks true).pair (quick_ranks false)) fun _ => le_rfl
  exact (z.pair d).after (tab_quick (n:=fun v : (Board × Mem ℕ) × Mem ℕ × Mem ℕ => extent v.1.1)
    (z:=fun _ => 0) (f:=fun v => entry v.1.2 (ink v.1.1.1 v.2)
      (min (v.1.1.2 v.2) (extent v.1.1.1))) (by circuit) (by circuit) (by circuit)) fun _ => le_rfl

end Alight
end NR15.Gate
