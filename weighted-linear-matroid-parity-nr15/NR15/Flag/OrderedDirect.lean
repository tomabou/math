import NR15.Flag.OrderedTape

/-! Prefix and interval certificates for the concrete correction
directions. If a principal output is the last trial of its arm,
the visible changes are charged without introducing any further
exception. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open Pf.Tag.Setting NR53.Wedge.Recover NR15.Root.Tags
variable {s : N → ℤ} {r t u : ℤ} {Y : Channel F N} {a : Choice o}

variable {E G L : Set N}
open Submodule

variable {l : Legs A start hub o stem v arm}
    {paint : J → ℤ} {a₁ : Choice o}
local notation "V" => fun r => zone F (shaded E s r)
local notation "D" => special l order

open NR15.Tier
variable {I K : Type} [LinearOrder K] {trial : I → N → F}
  {key : I → K} {slot : J → Choice o → I} {cols : J → N → F} {B : Type} {w : B → N → F} {src : B → I} {rank : B → ℕ} {ord : I → I → Prop}
  {pos : J → B} {side : J → Choice o}
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

local notation "Q" => gate A start hub o stem v arm order
local notation "P" => fun i => high F w rank (pos i)

variable {b₁ b₂ : F}

def Settles (_l : Legs A start hub o stem v arm) (w : B → N → F)
    (rank : B → ℕ) (pos : J → B) (i : J) :=
  ∀ e : Dual F (N → F), Quiet w rank (pos i) e → e (w (pos i)) = 0 →
    ∀ a : Choice o, e (Heavy.update A start hub (used stem v a) (arm i)) = 0

namespace Focused
variable (h : Focused l order trial slot ord src w rank pos side)
include h

def head (i : J) : Position o stem v start hub arm A where
  old := prior order i
  initial := high F w rank (pos i)
  earlier := fun j t a => h.prev_le i (reached _ _ _ _ _ _ _ (prior order i) j t a)

theorem other (d : l.read i x = 0) (e : l.read i y = 0) :
    arm i ∉ P i ⊔ span F {x,y} := by
  have z : span F {x,y} ≤ LinearMap.ker (l.read i) := by
    apply span_le.mpr
    rintro k m
    rcases Set.mem_insert_iff.mp m with rfl|g
    · exact d
    rw [Set.mem_singleton_iff.mp g]
    exact e
  exact fun b => one_ne_zero ((l.self i).symm.trans ((sup_le (h.clear i) z) b))

theorem later (b : Adjustment l i (P i) (w (pos i)) x b₁) (t : order i < order j) :
    advance (P i) (arm i) b₁ x ≤ P j := by
  have u := h.grows t
  apply sup_le u
  rw [span_singleton_le_iff_mem]
  exact (b.works.eq u).mp (subset_span ⟨_,h.sorted t,rfl⟩)

omit h in
theorem finished (b : Adjustment l i (P i) (w (pos i)) x b₁)
    (d : Settles l w rank pos i) (a : Choice o) :
    T a i ∈ advance (P i) (arm i) b₁ x := by
  by_contra n
  obtain ⟨e,t,u⟩ := outside n
  have q : Quiet w rank (pos i) e :=
    fun k m => u _ (Submodule.mem_sup_left (subset_span ⟨k,m,rfl⟩))
  have w' := (b.works.eq (show P i ≤ advance (P i) (arm i) b₁ x from le_sup_left)).mpr
    (Submodule.mem_sup_right (subset_span (Set.mem_singleton _)))
  exact t (d _ q (u _ w') a)

end Focused
end NR15.Flag.Ordered

