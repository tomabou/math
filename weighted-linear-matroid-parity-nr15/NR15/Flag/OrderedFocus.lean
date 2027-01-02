import NR15.Flag.OrderedReplace
import NR15.Flag.OrderedSize

/-! It suffices that the principal columns of a heavy star follow
the order of its arms. Side responses and any extra columns are
free to interleave with them. -/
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
    {paint : J → ℤ} {b : Choice o}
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


structure Focused (l : Legs A start hub o stem v arm) (order : J → ℕ)
    (trial : I → N → F) (slot : J → Choice o → I)
    (ord : I → I → Prop) (src : B → I) (w : B → N → F) (rank : B → ℕ)
    (pos : J → B) (side : J → Choice o) : Prop where
  main : Trace F ord trial src w rank
  read : ∀ i a, trial (slot i a) = Heavy.update A start hub (used stem v a) (arm i)
  uniq : Function.Injective pos
  first : ∀ i, src (pos i) = slot i (side i)
  own : ∀ i, l.read i (w (pos i)) ≠ 0
  prev : ∀ i t, rank (pos i) < rank t → l.read i (w t) = 0
  silent : ∀ i (e : Dual F (N → F)), Quiet w rank (pos i) e → e (w (pos i)) ≠ 0 →
    ∀ j, order j < order i → ∀ a, e (trial (slot j a)) = 0

namespace Focused
variable (h : Focused l order trial slot ord src w rank pos side)
include h

theorem prev_le (i : J) : (Q i).initial ≤ P i := by
  apply covers.le
  intro j d a
  rw [← h.read]
  apply h.main.vanish
  intro e z m
  exact h.silent _ _ z m _ d _

theorem clear (i : J) : P i ≤ LinearMap.ker (l.read i) := by
  apply span_le.mpr
  rintro _ ⟨j,m,rfl⟩
  exact h.prev _ _ m

theorem succ (i : J) : R (side i) ≠ 0 := by
  have z := h.main.leading (pos i)
  rw [h.first,h.read] at z
  intro e
  have k : T (side i) i ∈ LinearMap.ker (l.read i) := by
    rw [LinearMap.mem_ker,l.projection]
    exact mul_eq_zero_of_left e _
  exact h.own _ ((z.eq (h.clear i)).mp k)

theorem simplify (q : Simple l order U i x) :
    Leads (P i) (w (pos i)) x := by
  have z := (h.main.leading (pos i)).flip
  rw [h.first,h.read] at z
  exact z.trans ⟨_,h.succ _,h.prev_le _ (q.realization _ (h.succ _))⟩

theorem sorted (u : order i < order j) : rank (pos j) < rank (pos i) := by
  by_contra! n
  have d : P j ≤ P i :=
    span_mono (Set.image_mono fun _ a => lt_of_le_of_lt n a)
  have k : trial (src (pos i)) ∈ P j := by
    rw [h.first,h.read]
    exact h.prev_le j (reached A start hub o stem v arm (prior order j) i u (side i))
  exact h.main.fresh _ (d k)

end Focused
end NR15.Flag.Ordered

