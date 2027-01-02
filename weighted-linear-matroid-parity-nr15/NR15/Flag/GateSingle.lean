import NR15.Flag.GateRibbon

/-! In its own color each regular arm produces a single selected
label. Its displayed vector has the one-correction form. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Pf.Tag.Setting
open NR53 NR53.Wedge NR53.Skew Module NR15.Tier.Tree Finset
open scoped Classical
variable {F N C H J : Type} [Field F] [DecidableEq N] [Fintype N] [Fintype C] [Fintype H]
  {o : C → H} {stem : H → N} {v : C → N → F}
  {start : Dual F (N → F)} {hub : N} {arm : J → N → F}
  {A : Wedge.Form F (N → F)} {U W : Submodule F (N → F)}
  {i j k : J} {x y z : N → F} {b : F} {p : H} {order : J → ℕ}
open NR15.Tier NR15.Flag.Ordered
variable {I K : Type} [LinearOrder K]
  {trial : I → N → F} {key : I → K} {slot : J → Choice o → I}
  {V : Submodule F (N → F)} {l : Legs A start hub o stem v arm}
  {a d : Choice o} {t : I}
local notation "G" => gate A start hub o stem v arm order
local notation "P" => upper A start hub o stem v arm order
local notation "T" => fun (a : Choice o) i => Heavy.update A start hub (used stem v a) (arm i)
local notation "R" => fun (a : Choice o) => Heavy.slope A start hub (used stem v a)

namespace Ribbon
variable (h : Ribbon A start hub o stem v arm order trial key slot)
include h

theorem substitute (c : Simple l order V i x) (b : R a ≠ 0) :
    Leads (before F trial key (slot i a)) (trial (slot i a)) x := by
  rw [h.read]
  exact ⟨R a,b,h.prev_le a (c.realization _ b)⟩

theorem unselected (c : Simple l order V i x) (b : R a ≠ 0)
    (d₀ : R d ≠ 0) (p : key (slot i a) < key (slot i d)) :
    slot i d ∉ greedy F trial key := by
  intro m
  apply m
  let W := before F trial key (slot i d)
  have e : x ∈ W := ((h.substitute c b).eq (before_le fun _ t =>
    mem_before F trial (t.trans p))).mp (mem_before F trial p)
  exact ((h.substitute c d₀).eq le_rfl).mpr e

theorem secondary (l : Legs A start hub o stem v arm)
    (n : ¬ special l order V i)
    (p : slot i d ∈ greedy F trial key) (m : trial (slot i d) ∈ V) : R d ≠ 0 := by
  intro q
  apply n
  refine ⟨_,⟨?_,?_⟩,m,fun e => p (h.prev_le d e)⟩
  · rw [h.read]
    exact reached A start hub o stem v arm (insert i (prior order i)) i (Set.mem_insert _ _) d
  change l.read i (trial (slot i d)) = 0
  rw [h.read,l.projection]
  exact mul_eq_zero_of_left q _

theorem unique (c : Simple l order V i x) (n : ¬ special l order V i)
    (b : R a ≠ 0)
    (best : ∀ t, R t ≠ 0 → t ≠ a → key (slot i a) < key (slot i t))
    (p : slot i d ∈ greedy F trial key) (m : trial (slot i d) ∈ V) : d = a := by
  have g := h.secondary l n p m
  exact by_contradiction fun e => h.unselected c b g (best d g e) p

end Ribbon
end NR15.Flag.Pf.Tag.Setting
