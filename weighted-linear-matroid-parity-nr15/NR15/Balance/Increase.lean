import NR15.Balance.Debit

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


namespace Adds
variable (z : Adds b D c D')
include z

theorem old_site (y : i ∈ cols b) : i ∈ sites c ↔ i ∈ sites b := by
  unfold sites
  rw [(origin c).leaders_iff,(origin b).leaders_iff,z.chief_old y]
  simp [z.tr y,y]

theorem depart : sites c = sites b ∪ Gate.fresh b c := by
  ext i
  by_cases u : i ∈ cols b
  · simp [z.old_site u,Gate.fresh,u]
  have t : i ∉ sites b := fun v => u (sites_col v)
  simp [t,Gate.fresh,u]

theorem inherited (l : Legal b D) (v : i ∈ cols b) : tip c D' i = tip b D i := by
  refine end_unique (z.live.final (z.tr v)) ?_
  rw [z.read v]
  have e := l.final v
  refine ⟨fun r => ⟨z.sub (e.1 r).1,(e.1 r).2⟩,?_⟩
  intro j _ m
  exact by_contra fun u => u (e.2 j (axis_mem u).1 m)

theorem credit_eq (l : Legal b D) (v : i ∈ cols b) : credit Q c D' i = credit Q b D i := by
  rw [credit,credit,z.inherited l v,z.input _ v]
  rw [countAt,countAt];congr 2
  ext j
  rw [section_iff,section_iff]
  constructor
  · rintro ⟨p₀,r,a₁⟩
    have u := z.low _ p₀ (r.trans ((tip_le b D i).trans_lt (row.mp (Gate.sub b v)).1))
    rw [z.output _ u] at a₁
    exact ⟨u,r,a₁⟩
  rintro ⟨u,r,a₁⟩
  rw [← z.output _ u] at a₁
  exact ⟨z.sub u,r,a₁⟩

theorem increases (l : Legal b D) (f₁ : Fit N Q c) (a₁ : 0 < Q) :
    bank Q c D' ≤ bank Q b D + worth N Q c (Gate.fresh b c) := by
  have y : Disjoint (sites b) (Gate.fresh b c) :=
    disjoint_left.mpr (fun _ v s₁ => (mem_sdiff.mp s₁).2 (sites_col v))
  rw [bank,z.depart,sum_union y,bank,←cost_of_set]
  exact Nat.add_le_add (sum_le_sum fun i v => (z.credit_eq l (sites_col v)).le)
    (sum_le_sum fun i _ => credit_le f₁ a₁ D' i)

theorem previous_tips (l : Legal b D) (p₀ : Tips b D w) (v : i ∈ cols b) :
    w i = tip c D' i := (p₀ _ v).trans (z.inherited l v).symm

end Adds


end NR15.Gate
