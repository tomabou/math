import NR15.Alight.Depend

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

def shadow (b : Board) (i : ℕ) := active b i && hue b i
def blackRows (b : Board) := dark (rows b) (hue b)
def blackSites (b : Board) := dark (sites b) (ink b)
def fog (b : Board) (m : Mem ℕ) : ℕ → Mem Bool
  | 0 => fun _ => false
  | n+1 => if shadow b n then store (fog b m n) (seed m n) true else fog b m n
def seen (b : Board) := fog b (marks b) (extent b)
def strong (b : Board) := tab false (extent b) fun i => ink b i || seen b i
def chosen (b : Board) := tab false (extent b) fun i => transit b i && decide (chief b i = i)
def thick (b : Board) (lo hi : ℕ) := dark (scope b lo hi) (strong b)

theorem chosen_iff : chosen b i = true ↔ i ∈ sites b := by
  rw [chosen,sites,(origin b).leaders_iff]
  by_cases v : i < extent b
  · rw [tab_in _ _ v];simp [tr_iff]
  rw [tab_out _ _ (le_of_not_gt v)]
  exact iff_of_false Bool.false_ne_true (fun z => v (row.mp (Gate.sub _ z.1)).1)

theorem in_scope : i ∈ scope b lo hi ↔ chosen b i = true ∧ lo ≤ i ∧ i < hi := by
  rw [chosen_iff];exact mem_pane
theorem in_sites (z : i ∈ sites b) : i < extent b := (row.mp (Gate.sub _ (sites_col z))).1
theorem fog_iff : fog b w n i = true ↔ ∃ j < n, shadow b j = true ∧ seed w j = i := by
  induction n with
  | zero => simp [fog]
  | succ n ih =>
    rw [fog]
    by_cases e : shadow b n = true ∧ seed w n = i
    · rw [ite_eq_left e.1,e.2,store_same]
      exact iff_of_true rfl ⟨n,Nat.lt_succ_self _,e⟩
    have v : (if shadow b n then store (fog b w n) (seed w n) true else fog b w n) i =
        fog b w n i := by
      split
      next z => exact store_other _ _ (fun a => e ⟨z,a.symm⟩)
      rfl
    rw [v,ih]
    refine ⟨fun ⟨j,l,q⟩ => ⟨j,Nat.lt_succ_of_lt l,q⟩,?_⟩
    rintro ⟨j,l,q⟩
    exact ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ l) (fun x => e (x ▸ q)),q⟩

theorem thick_iff (z : i ∈ scope b lo hi) :
    i ∈ thick b lo hi ↔ ink b i = true ∨ i ∈ (blackRows b).image (chief b) := by
  rw [thick,mem_dark,and_iff_right z,strong,tab_in _ _ (in_sites (mem_pane.mp z).1),
    Bool.or_eq_true,seen,fog_iff,mem_image]
  exact or_congr Iff.rfl ⟨fun ⟨j,u,q,y⟩ =>
    ⟨j,mem_dark.mpr ⟨row.mpr ⟨u,((Bool.and_eq_true _ _).mp q).1⟩,
      ((Bool.and_eq_true _ _).mp q).2⟩,y⟩,fun ⟨j,v,y⟩ =>
      ⟨j,(row.mp (mem_dark.mp v).1).1,(Bool.and_eq_true _ _).mpr
        ⟨(row.mp (mem_dark.mp v).1).2,(mem_dark.mp v).2⟩,y⟩⟩

theorem thick_bound (f : Fit N Q b) (a₀ : (blackSites b).card ≤ Q) :
    (thick b lo hi).card ≤ 2*Q := by
  have z : thick b lo hi ⊆ blackSites b ∪ (blackRows b).image (chief b) := by
    intro i g
    have y := (mem_dark.mp g).1
    exact mem_union.mpr (((thick_iff y).mp g).imp_left
      (fun x => mem_dark.mpr ⟨(mem_pane.mp y).1,x⟩))
  rw [two_mul]
  exact (card_le_card z).trans ((card_union_le ..).trans
    (Nat.add_le_add a₀ (card_image_le.trans f.black)))

end Alight
end NR15.Gate
