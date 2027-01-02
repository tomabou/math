import NR15.Flag.GateColor

/-! A new representative can be paid for when it first becomes
necessary. When it occurs as the earliest visible arm later on, it was
already born without any older surviving representative. -/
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

def Birth (A : Wedge.Form F (N → F)) (start : Dual F (N → F)) (hub : N)
    (o : C → H) (stem : H → N) (v : C → N → F) (arm : J → N → F)
    (order : J → ℕ) (i : J) :=
  arm i ∉ upper A start hub o stem v arm order i ∧
    ∀ j ∈ prior order i, arm j ∈ upper A start hub o stem v arm order i

local notation "G" => gate A start hub o stem v arm order
local notation "P" => upper A start hub o stem v arm order
local notation "B" => Birth A start hub o stem v arm order

theorem born (g : (direct o stem v start hub arm).NeutralFree A)
    (e : Earliest (G i).initial arm order (prior order i) j) : B j := by
  have le : P j ≤ (G i).initial := below (extend_prior (show order j < order i from e.old))
  refine ⟨fun h => e.live (le h),?_⟩
  intro k h
  have t : order k < order j := h
  have d : arm k ∈ (G i).initial := by
    by_contra n
    exact (e.first k (t.trans e.old) n).not_gt t
  by_contra z
  obtain ⟨c,r⟩ := on_line g (reached _ _ _ _ _ _ _ (insert j (prior order j)))
    (Set.mem_insert_of_mem _ h) z (Set.mem_insert _ _)
  apply e.live
  simpa using (G i).initial.add_mem (le r) ((G i).initial.smul_mem c d)

def armed (A : Wedge.Form F (N → F)) (start : Dual F (N → F)) (hub : N)
    (o : C → H) (stem : H → N) (v : C → N → F) (arm : J → N → F) (s : Set J) :=
  outputs A start hub o stem v arm s ⊔ Submodule.span F (arm '' s)

local notation "D" => armed A start hub o stem v arm

theorem armed_mono {s t : Set J} (e : s ⊆ t) :
    D s ≤ D t :=
  sup_le_sup (below e) (Submodule.span_mono (Set.image_mono e))

namespace Legs
variable (l : Legs A start hub o stem v arm)

theorem no_overlap (i : J) :
    D (prior order i) ≤ LinearMap.ker (l.read i) := by
  apply sup_le
  · exact l.forward.trans inf_le_right
  exact missing fun j h => l.one (order:=order) (show order j < order i from h)

include l in
theorem free (i : J) : arm i ∉ D (prior order i) :=
  fun a => one_ne_zero ((l.self i).symm.trans (l.no_overlap i a))

end Legs

theorem add_birth (l : Legs A start hub o stem v arm)
    (e : B i) (m : x ∈ P i) (g : l.read i x ≠ 0) :
    x ∉ D (prior order i) ⊔ Submodule.span F {arm i} := by
  intro h
  obtain ⟨s,t,u,r,h⟩ := Submodule.mem_sup.mp h
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp r
  have n : a ≠ 0 := by
    intro b
    rw [b,zero_smul,add_zero] at h
    exact g (l.no_overlap i (h ▸ t))
  have k : D (prior order i) ≤ P i :=
    sup_le (below (Set.subset_insert _ _)) (missing e.2)
  have d := (P i).sub_mem m (k t)
  rw [← h,add_sub_cancel_left] at d
  apply e.1
  simpa only [inv_smul_smul₀ n] using (P i).smul_mem a⁻¹ d

end NR15.Flag.Pf.Tag.Setting
