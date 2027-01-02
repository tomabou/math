import NR15.Flag.OrderedBox

/-! Transport through a parent shear. The shear is injective.
Projection to spokes is injective only on the actual span of local
outputs, which suffices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Wedge NR53.Wedge.Recover NR53.Skew NR15.Root.Tags
  NR15.Tier.Tree NR15.Flag.Pf.Tag.Setting Finset
open scoped Classical
variable {F N H D : Type} [Field F] [Fintype N] [DecidableEq N] [DecidableEq D]
  {Q : H → Tagged F N D} {m t : H} {S T R : Set H}
  {pay : D → ℤ} {own : H → Set D} {w b : ℤ} {stem : H → N}
  {X Y : Channel F N} {B : Finset D}
  {P : Tagged F N D} {M : Channel F N →ₗ[F] Channel F N} {j : N}

open NR15.Tier Submodule
variable {I K : Type} [DecidableEq I] [LinearOrder K]
  {blank i : I} {v : I → N → F} {label : I → Finset D} {rank : I → ℕ}

variable {c : I → Channel F N} {key : I → K}
  {L : (N → F) →ₗ[F] (N → F)} {x : I → N → F}

structure Raw (j : N) (blank : I) (c : I → Channel F N) (v : I → N → F)
    (L : (N → F) →ₗ[F] (N → F)) (key : I → K) : Prop where
  empty : c blank = 1
  last : ∀ i, i ≠ blank → key i < key blank
  spoke_eq : ∀ i, i ≠ blank → spoke F j (response (coord F j) (c i)) = c i
  read : ∀ i, response (coord F j) (c i) = L (v i)
  inj : Function.Injective L

namespace Raw
variable (h : Raw j blank c v L key)
include h

theorem mapped (i : I) : (before F v key i).map ((spoke F j).comp L) = before F c key i := by
  have ne (k : I) (u : key k < key i) : k ≠ blank := by
    rintro rfl
    exact (h.last i (fun e => u.ne (congrArg key e.symm))).not_ge u.le
  have a (k : I) (u : key k < key i) :
      ((spoke F j).comp L ∘ v) k = c k := by
    rw [Function.comp_apply,LinearMap.comp_apply,← h.read,h.spoke_eq _ (ne _ u)]
  rw [before_map]
  exact congrArg (span F) (Set.EqOn.image_eq (fun k u => a k u))

theorem itself (i : I) (n : i ≠ blank) :
    i ∈ greedy F c key ↔ i ∈ greedy F v key := by
  constructor
  · intro m g
    apply m
    rw [← h.mapped i,← h.spoke_eq i n,h.read]
    exact mem_map_of_mem g

  intro m g
  have u := Submodule.mem_map_of_mem (f:=response (coord F j)) g
  rw [before_map,show response (coord F j) ∘ c = L ∘ v from funext h.read,
    ← before_map,h.read] at u
  obtain ⟨y,a,q⟩ := u
  exact m (h.inj q ▸ a)

theorem unit : blank ∈ greedy F c key := by
  have t : before F c key blank ≤ LinearMap.ker vac.toLinearMap := by
    apply before_le
    intro i p
    change vac (c i) = 0
    rw [← h.spoke_eq i (fun e => p.ne (congrArg key e)),vac_spoke]
  intro q
  have m : vac (c blank) = 0 := t q
  rw [h.empty,map_one] at m
  exact one_ne_zero m

theorem zero : v blank = 0 := by
  apply h.inj
  rw [← h.read,h.empty,map_zero]
  simp [response]

theorem free (i : I) : L (v i) j = 0 := by
  rw [← h.read]
  exact response_zero _

omit h in
def display (j : N) (L : (N → F) →ₗ[F] (N → F)) (blank : I) (x : I → N → F)
    (i : I) : Channel F N :=
  if i = blank then 1 else spoke F j (L (x i))

theorem copy
    (t : ∀ i ∈ greedy F v key, Leads (before F v key i) (v i) (x i)) :
    Copy F c key (display j L blank x ∘ Subtype.val) := by
  intro i
  rw [Function.comp_apply,display]
  split
  next e =>
    rw [e,h.empty]
    exact ⟨1,one_ne_zero,by simp⟩
  next n =>
    have w := (t i.val ((h.itself _ n).mp i.prop)).map ((spoke F j).comp L)
    rw [h.mapped,LinearMap.comp_apply,← h.read,h.spoke_eq _ n] at w
    exact w

end Raw
end NR15.Flag.Ordered
