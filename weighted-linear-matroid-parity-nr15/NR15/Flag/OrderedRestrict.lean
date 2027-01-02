import NR15.Flag.OrderedEndpoint

/-! Every strict output prefix is stable under restriction to
one grade, even when the solver used intermediate columns that
mix grades. -/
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

variable (h : Focused l order trial slot ord src w rank pos side)
  (c : Certified l s E G paint)
  (f : Adjustment l i (high F w rank (pos i)) (w (pos i)) x b₁)
  (d : Settles l w rank pos i)
  (leg : Coordinate l)
local notation "M" => advance (P i) (arm i) b₁ x


variable [Finite B] (mono_t : ∀ t, mono s (trial t))

include h mono_t in
theorem Focused.project (i : J) (r : ℤ) :
    P i ≤ (P i).comap (mask F (shaded Set.univ s r)) := by
  have e : Switch F w (trial ∘ src) rank := fun i => (h.main.leading i).flip
  dsimp only
  rw [e.same]
  apply span_le.mpr
  rintro _ ⟨j,t,rfl⟩
  have u : trial (src j) ∈ zone F Set.univ :=
    zone_iff.mpr fun _ _ => Set.mem_univ _
  change mask F (shaded Set.univ s r) (trial (src j)) ∈ high F (trial ∘ src) rank (pos i)
  by_cases q : trial (src j) ∈ zone F (shaded Set.univ s r)
  · rw [on_zone.mp q]
    exact subset_span ⟨_,t,rfl⟩
  rw [shade_off (mono_t _) u q]
  exact zero_mem _

omit [Finite B] in
theorem contact_price
    (p : Wedge.Priced 0 s 0 (-t) start start)
    (q : solid s r x) (m : start x ≠ 0) : r = t := by
  by_contra n
  apply m
  have b : x = ∑ i, x i • axis F i := by
    ext i
    exact (embed_at (f:=id) Function.injective_id x i).symm
  rw [b,map_sum]
  apply sum_eq_zero
  intro i _
  by_cases e : x i = 0
  · simp [e]
  have z : start (axis F i) = 0 := by
    by_contra a
    have u := (p.lower _ a).2
    rw [q i e] at u
    omega
  rw [map_smul,z,smul_zero]

end NR15.Flag.Ordered

