import NR15.Balance.Increase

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


namespace New
def arrivals (b : Board) (n : ℕ) := (sites b).filter fun i => n ≤ i
def places (b : Board) (n : ℕ) (β : Bool) := colored (ink b) (arrivals b n) β
def request (b : Board) (n : ℕ) : Gather.Request :=
  (extent b,tab false (extent b) (fun i => Alight.chosen b i && decide (n ≤ i)),
    tab false (extent b) (ink b))
def input (u : Spec) (b : Board) (D : Factors F) (n : ℕ) : Gather.Layout (Link F) :=
  ((machine u b D,sheet (tall u) (short u) b),request b n)
def vectors (u : Spec) (b : Board) (D : Factors F) (n : ℕ) :=
  Gather.readout (kernel F) (input u b D n)

theorem arrivals_eq (g : Adds b D c D') :
    arrivals c (extent b) = fresh b c := by
  ext i
  rw [arrivals,fresh,mem_filter,mem_sdiff]
  exact and_congr_right (fun v => not_lt.symm.trans (not_congr (g.before (sites_col v))))

theorem data (l : Legal b D) (a₁ : Fit (tall u) (short u) b) (z : i ∈ arrivals b n) :
    WP.Data (vectors u b D n i) (axis b D i) := by
  obtain ⟨v,r⟩ := mem_filter.mp z
  have q := in_sites v
  simp only [vectors,Gather.readout,input,request,tab_in _ _ q,chosen_iff.mpr v,
    decide_eq_true r,Bool.and_self,ite_eq_left rfl]
  exact kernel_data l a₁ _ (sites_col v) _ _

theorem head (l : Legal b D) (a₁ : Fit (tall u) (short u) b) (z : i ∈ arrivals b n) :
    WP.hi (vectors u b D n i) = tip b D i := by
  have h := data l a₁ z
  refine end_unique ⟨fun r => ?_,fun j _ y₀ => by_contra fun g =>
    (h.large j g).not_gt (Nat.lt_succ_of_le y₀)⟩ (l.final (sites_col (mem_filter.mp z).1))
  have t₀ := (h.high.resolve_left (fun e => r.ne' e.1)).2
  exact ⟨(axis_mem t₀).1,t₀⟩

theorem rates_le (β : Bool) :
    Gather.rates (request b n) β ≤ (places b n β).card := by
  refine card_le_card ?_
  intro i v
  obtain ⟨g,h,e⟩ := Gather.mem_indices.mp v
  change i < extent b at g
  simp only [request,tab_in _ _ g,Bool.and_eq_true,decide_eq_true_eq,chosen_iff] at h e
  exact mem_colored.mpr ⟨mem_filter.mpr h,fun q => e.trans q⟩

theorem quick_request :
    Quick F (fun x : Board × ℕ => extent x.1) (fun x => request x.1 x.2) := by
  let n (x : Board × ℕ) := extent x.1
  have z := Quick.fixed (F:=F) n Fixed.var
  have c₀ := z.first.after quick_chosen fun _ => le_rfl
  have w₁ := (z.pair c₀).after
    (tab_quick (n:=fun v : (Board × ℕ) × Mem Bool => extent v.1.1) (z:=fun _ => false)
      (f:=fun v => v.1.2 v.2 && decide (v.1.1.2 ≤ v.2)) (by circuit) (by circuit) (by circuit))
    (fun _ => le_rfl)
  exact (z.thenFixed (g:=n) (by unfold n;circuit)).pair
    (w₁.pair (Gate.tab_quick (n:=n) (z:=fun _ => false) (f:=fun v => ink v.1.1 v.2)
      (by unfold n;circuit) (by circuit) (by circuit)))
end New


end NR15.Gate
