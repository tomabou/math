import NR15.Flag.OrderedTint

/-! Localized color spaces and their coordinate projections. -/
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

def zone (F : Type) [Field F] (E : Set N) :=
  LinearMap.ker (mask F E - LinearMap.id)

theorem on_zone : x ∈ zone F E ↔ mask F E x = x := by
  rw [zone,LinearMap.mem_ker,LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero]

theorem bit (E : Set N) (x : N → F) (i : N) :
    mask F E x i = if i ∈ E then x i else 0 := rfl

theorem zone_iff : x ∈ zone F E ↔ ∀ i, x i ≠ 0 → i ∈ E := by
  rw [on_zone]
  constructor
  · intro p i h
    by_contra n
    have t := congrFun p i
    rw [bit,ite_eq_right n] at t
    exact h t.symm
  intro p
  ext i
  rw [bit]
  split
  · rfl
  next k => exact (not_ne_iff.mp (mt (p i) k)).symm

theorem individual (e : E ⊆ G) (h : x ∈ zone F E) : x ∈ zone F G :=
  zone_iff.mpr fun i q => e (zone_iff.mp h i q)

theorem mask_off (z : ∀ i, x i ≠ 0 → i ∉ E) : mask F E x = 0 := by
  ext i
  rw [bit,Pi.zero_apply]
  split
  next e => exact by_contradiction fun n => z i n e
  rfl

theorem pass (e : E ⊆ G) (x : N → F) :
    mask F E (mask F G x) = mask F E x := by
  ext i
  rw [bit,bit,bit]
  by_cases k : i ∈ E
  · rw [ite_eq_left (e k)]
  rw [ite_eq_right k,ite_eq_right k]

theorem atom (e : hub ∈ E) : axis F hub ∈ zone F E :=
  on_zone.mpr ((mask_axis _ _).trans (ite_eq_left e))

theorem zone_bound (F : Type) [Field F] (E : Set N) :
    finrank F (zone F E) ≤ #(univ.filter (fun i => i ∈ E)) := by
  let V := univ.filter (fun i => i ∈ E)
  let M := V.image (axis F)
  have b : zone F E ≤ span F (↑M : Set (N → F)) := by
    intro x e
    have w : x = ∑ i, x i • axis F i := by
      ext i
      exact (embed_at (f:=id) Function.injective_id x i).symm
    rw [w]
    apply sum_mem
    intro i _
    by_cases k : x i = 0
    · rw [k,zero_smul]
      exact zero_mem _
    exact smul_mem _ _ (subset_span (mem_image.mpr ⟨_,mem_filter.mpr
      ⟨mem_univ _,zone_iff.mp e i k⟩,rfl⟩))
  exact (Submodule.finrank_mono b).trans
    ((finrank_span_finset_le_card M (R:=F)).trans card_image_le)

def shaded (E : Set N) (s : N → ℤ) (r : ℤ) := {i | i ∈ E ∧ s i = r}

theorem shaded_iff : x ∈ zone F (shaded E s r) ↔ x ∈ zone F E ∧ solid s r x := by
  rw [zone_iff,zone_iff]
  exact ⟨fun e => ⟨fun i h => (e i h).1,fun i h => (e i h).2⟩,
    fun e i h => ⟨e.1 i h,e.2 i h⟩⟩

theorem shade_off (h : mono s x) (e : x ∈ zone F E) (q : x ∉ zone F (shaded E s r)) :
    mask F (shaded E s r) x = 0 := by
  obtain ⟨u,a⟩ := h
  have t : u ≠ r := fun z => q (shaded_iff.mpr ⟨e,z ▸ a⟩)
  exact mask_off (fun i p y => t ((a i p).symm.trans y.2))

end NR15.Flag.Ordered
