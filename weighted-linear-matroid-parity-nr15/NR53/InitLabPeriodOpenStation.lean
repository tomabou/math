import NR53.InitLabPeriodLaunchInput
import NR53.InitLabPeriodRegister
import NR53.InitLabPeriodClearance

/-! A single choice of labels and original dictionary certifies all large cut pages and all retained ordinary pages. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Phys.Bands Phys.Bands.Level
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
    {n D d e u r m N t : ℕ} {x : Cabinet F} {h : Pile F} {i j k a b : Fin n}
open Tables
open scoped Classical
variable {a : Settings} {A : Mat F a.1.1 a.1.2} {w : Fin a.1.2 → ℤ}
  {L : Prices a.1.1 d} {z : State F} {V : Selection a.1.2}
  {k : ℕ} {δ : ℝ} {reader : Reader F}
open Matrix Skew Skew.Hubs Wedge Wedge.Recover Packing
variable {A₀ : Mat F a.1.1 a.1.2} {V₀ : Type} [Fintype V₀]
  {j₀ : V₀ → Fin (width z)} {k₀ : V₀ → ℕ}

set_option maxHeartbeats 900000 in
theorem position_current (q : Current a A₀ w L z) (h : 0 < a.2.1.1) (b₁ : Supports z N)
    (inj : Function.Injective j₀)
    (cuts : ∀ i, Virtual (height z) (a.2.1.1^4) (cabinet z) (a.2.1.1^2) (k₀ i) (j₀ i)) :
    ∃ (τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z))
      (C : Matrix (Fin (width z)) (Fin (width z)) F) (s : Fin (width z) → ℤ)
      (R : Recovery.Region) (v : V₀ → R.H) (P : V₀ → Tagged F (Fin (width z)) (Fin a.1.2)),
      Source A₀ w (selected a z) (live a z) τ C s z.2.1.1 ∧
      Verified (cabinet z) C (Recording.label τ) s ∧
      Front.paint (width z) (cabinet z).1.1 = s ∧
      Branched.Names (layout τ) z.2.1.2.2 ∧
      InSync (layout τ) C s z.2.1.2.1 ∧
      CutRegister (cabinet z) C (Recording.label τ) s (height z) a.1.2 (a.2.1.1^2) (a.2.1.1^4)
        z.2.2 j₀ k₀ (ticket τ) R v P ∧
      Launched a z N τ := by
  obtain ⟨n,τ,C,s,g,y,b,z₀⟩ := q.full.shared
  obtain ⟨M,_,_,_,_,_,_,_,_,_,_,c⟩ := q.full.ready
  have u : M = n := c.length.symm.trans g.filed.length
  subst M
  have e : width z = n := c.length
  subst n
  have a₁ := from_source g c q.ordered
  have dead (i) (w : dummyRow τ i) : Level.depth (cabinet z) i.val = 0 := by
    apply g.flat_other c
    rw [on_leg]
    rintro ⟨j,b⟩
    exact (not_temporary b (mem_image.mpr ⟨j,mem_univ _,rfl⟩)).1 w
  have h₀ : 0 < a.2.1.1^4 := pow_pos h _
  obtain ⟨R,v,P,f⟩ := a₁.register (r:=height z) (α:=ticket τ)
    rfl c.stack.root.data.bound g.filed.trace.paint b dead h₀ inj cuts
  refine ⟨τ,C,s,R,v,P,g,a₁,g.filed.trace.paint,y.names,z₀,f,?_⟩
  exact a₁.position (r₀:=height z) rfl c.stack.root.data.bound g.filed.trace.paint b dead
    (fun i => q.sums _ i.isLt) b₁.count b₁.height h₀ (a.2.1.1^2) (limit a)
    z.2.1.2.2 (B₀:=smallLimit a) (Nat.le_add_right ..)

/-! Reuse the same initial physical state for the weaker postorder invariant. -/
theorem Launched.stationed
    {τ : Reprice.Task (Ordinary.Name a.1.2 (live a z)) (width z)}
    {C : Matrix (Fin (width z)) (Fin (width z)) F} {s : Fin (width z) → ℤ}
    (q : Launched a z N τ) (v : Verified (cabinet z) C (Recording.label τ) s)
    (u : height z ≤ width z) :
    Stationed (entryStock a z) z.2.1.2.2 (ticket τ) (a.2.1.1^2) (limit a)
      (smallLimit a) 0 N (firstLabel (width z) (a.2.1.1^2) (cabinet z))
      (cabinet z) (start (firstDepot a z) 0) :=
  Positioned.stationed q (v.clearance (r₀:=height z) rfl u _ _ _ _ _ _)

end NR53.Branched.Rescan.Period
