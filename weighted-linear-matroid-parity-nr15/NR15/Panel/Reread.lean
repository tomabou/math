import NR15.Panel.Source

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

variable {b₀ : Board} {u₀ : ℕ} {v₀ : Verdict} {s₀ : Mem Bool}
namespace Panel
variable {a₁ a₂ : Page F} {J : ListId} {G₁ G₂ Z₁ : Grid F}
variable {kr : WP.Batch.Kernel F X} {dr : WP.Batch.Driver X} {m₀₀ : Mem ℕ}


def strict (k : WP.Batch.Kernel F X) : WP.Batch.Kernel F X where
  lhs := k.lhs
  rhs := k.rhs
  after := fun z => if z.2.1 < z.2.2.1 then k.after z else 0
  pa := k.pa
  pb := k.pb
  pc := by
    have t : Fixed F (fun z : X × ℕ × ℕ × F => decide (z.2.1 < z.2.2.1)) := by circuit
    simpa only [decide_eq_true_eq] using t.branch k.pc (show Fixed F
      (fun _ : X × ℕ × ℕ × F => (0:F)) by circuit)

def task (b : Board) (w : Mem ℕ) (lo hi : ℕ) (dr : WP.Batch.Driver X) :
    Gather.Layout X := ((dr,panel b lo hi),request b w lo hi)
def taken (kr : WP.Batch.Kernel F X) (dr : WP.Batch.Driver X) (b : Board) (w : Mem ℕ)
    (lo hi : ℕ) :=
  Gather.readout (strict kr) (task b w lo hi dr)

theorem strict_eq (kr : WP.Batch.Kernel F X) (dr : WP.Batch.Driver X) (j i : ℕ) :
    (strict kr).raw dr j i = if i < j then kr.raw dr j i else 0 := rfl

theorem vector_eq (r : j ∈ sights b w lo hi) :
    WP.vec (taken kr dr b w lo hi j) i =
      if i ∈ region b lo hi (ink b j) then (if i < j then kr.raw dr j i else 0) else 0 := by
  have p₁ := in_sites (sight.mp r).1
  have e : (request b w lo hi).2.2 j = ink b j := tab_in _ _ p₁
  have l : j < (request b w lo hi).1 := p₁
  simp only [taken,task,Gather.readout,tab_in _ _ l,ite_eq_left (included.mpr r),e]
  let s := side (panel b lo hi) (ink b j)
  have g : WP.vec ((strict kr).run dr s j) = WP.pick s.2 ((strict kr).raw dr j) s.1 :=
    (WP.picked ..).cells
  rw [g,WP.pick,strict_eq]
  by_cases e₀ : i ∈ region b lo hi (ink b j)
  · rw [ite_eq_left ((displayed b lo hi (ink b j)).mem i |>.mp e₀),ite_eq_left e₀]
  rw [ite_eq_right (mt ((displayed b lo hi (ink b j)).mem i).mpr e₀),ite_eq_right e₀]

theorem sample (z : Firm b D) (g : Honest b D lo hi (kr.raw dr))
    (r : j ∈ sights b w lo hi) (h : Reached b D i) (v : lo ≤ i) :
    WP.vec (taken kr dr b w lo hi j) i = axis b D j i := by
  obtain ⟨m,l,u,_⟩ := sight.mp r
  have t₀ := sites_col m
  rw [vector_eq r]
  split
  · split
    · next s₁ => exact g j ⟨t₀,l,u⟩ i h v s₁
    next s₁ => exact (triangle _ _ _ t₀ _ h.member (le_of_not_gt s₁)).symm
  next s₁ =>
    symm
    by_contra a₂
    refine s₁ (in_region.mpr ⟨mem_pane.mpr ⟨h.member,v,(axis_mem a₂).2.trans u⟩,?_⟩)
    have h₁ := z.pure _ t₀ _ h.member a₂
    by_cases e : ink b j = true
    · exact Or.inl e
    exact Or.inr (Bool.eq_true_of_not_eq_false fun k => h₁ (k.trans (Bool.eq_false_iff.mpr e).symm))

theorem missing (y : j ∉ sights b w lo hi) :
    taken kr dr b w lo hi j = WP.empty F := by
  by_cases l : j < (request b w lo hi).1
  · simp only [taken,task,Gather.readout,tab_in _ _ l]
    exact ite_eq_right (mt included.mp y)
  simp only [taken,task,Gather.readout,tab_out _ _ (le_of_not_gt l)]

end Panel
end NR15.Gate
