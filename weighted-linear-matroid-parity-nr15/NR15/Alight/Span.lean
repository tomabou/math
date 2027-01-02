import NR15.Alight.Thick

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

structure Close (N Q h : ℕ) (b : Board) (D : Factors F) (w : Mem ℕ) : Prop where
  fit : Fit N Q b
  small : (blackSites b).card ≤ Q
  firm : Firm b D
  high : upper b D w
  one : 0 < Q
  bound : N < 2^h

structure Segment (b : Board) (lo hi : ℕ) : Prop where
  basic : sources b ≤ lo
  order : lo ≤ hi
  endAt : hi ≤ extent b

namespace Close
variable (z : Close N Q h b D w)
include z

theorem room (j : ℕ) : length Q b w j ≤ 4*N := by
  have x := (count_bound b (w j) (ink b j)).trans (panel_width ..)
  have := z.fit.bound
  have := z.fit.short
  have := z.one
  change countAt b (w j) (ink b j) + (2*Q+1) ≤ 4*N
  omega

theorem interval (s : Segment b lo hi) :
    Sponsor.Interval (scope b lo hi) (chosen b) (length Q b w) N lo hi := by
  refine ⟨?_,fun _ v => mem_Ico.mpr (mem_pane.mp v).2,s.order,s.endAt.trans z.fit.bound,
    fun j _ => z.room j⟩
  exact fun _ v => ⟨fun g => in_scope.mpr ⟨g,mem_Ico.mp v⟩,fun g => (in_scope.mp g).1⟩

theorem depth (s : Segment b lo hi) (C : Columns F) :
    Sponsor.SetUp (scope b lo hi) (thick b lo hi) (length Q b w)
      (wire b w lo C) N h 1 (strong b) := by
  refine ⟨⟨filter_subset ..,?_,?_⟩,fun i v =>
    ⟨fun y => mem_dark.mpr ⟨v,y⟩,fun y => (mem_dark.mp y).2⟩,
    fun i v => (in_sites (mem_pane.mp v).1).trans_le z.fit.bound,z.bound,one_pos⟩
  · intro i _
    exact (thick_bound z.fit z.small).trans_lt ((Nat.lt_succ_self _).trans_le (Nat.le_add_left ..))
  intro j v k _ r
  obtain ⟨y,_,_,_,e,q,l,l₀,c₀⟩ := wire_ne z.high v s.basic r
  rw [e]
  refine ⟨c₀,l₀,?_⟩
  rcases (section_iff.mp (spot_in y)).2.2 with g|g
  · exact .inl ((thick_iff v).mpr (.inl g))
  exact .inr ((thick_iff c₀).mpr (.inr (mem_image.mpr
    ⟨_,mem_dark.mpr ⟨Gate.sub _ q,g⟩,rfl⟩)))
end Close

theorem quick_chosen : Quick F extent chosen := by
  have q := (Quick.fixed (F:=F) extent Fixed.var).pair quick_marks
  exact q.after (Gate.tab_quick (n:=fun x : Board × Mem ℕ => extent x.1) (z:=fun _ => false)
    (f:=fun x => transit x.1.1 x.2 && decide (seed x.1.2 x.2 = x.2))
    (by circuit) (by circuit) (by circuit)) (fun _ => le_rfl)

theorem quick_seen : Quick F extent seen := by
  have q := (Quick.fixed (F:=F) extent Fixed.var).pair quick_marks
  refine q.after (l:=fun x : Board × Mem ℕ => extent x.1)
    (g:=fun x => fog x.1 x.2 (extent x.1)) ?_ (fun _ => le_rfl)
  refine Quick.loop (n:=fun x : Board × Mem ℕ => extent x.1)
    (s:=fun x => fog x.1 x.2) (d:=fun _ => 0)
    (r:=fun v => if shadow v.1.1.1 v.1.2 then store v.2 (seed v.1.1.2 v.1.2) true else v.2)
    (by circuit) (Quick.fixed _ ?_) (Quick.fixed _ (by circuit)) (fun _ _ _ => rfl) (by simp)
  simp only [fog];circuit

theorem quick_strong : Quick F extent strong := by
  have q := (Quick.fixed (F:=F) extent Fixed.var).pair quick_seen
  exact q.after (Gate.tab_quick (n:=fun x : Board × Mem Bool => extent x.1) (z:=fun _ => false)
    (f:=fun x => ink x.1.1 x.2 || x.1.2 x.2)
    (by circuit) (by circuit) (by circuit)) (fun _ => le_rfl)

end Alight
end NR15.Gate
