import NR15.Flag.FloodBase
import NR15.Flag.AuxScene

/-! One physical layer on an entire cell. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
    {Q : H → Tagged F (Fin N) L}


open NR53.Phys.Bands NR15.Tier
variable {M : Fold.Panel F} {m : ℕ} {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {j : Fin N} [DecidableEq F]



open Shadow
variable {Q₀ : Set (Fin N)} {W : Fin N → Fin N → F}
    {Z : Fin N → F} {t : ℕ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (walk : Pale.Walk x A τ f pay s Y B E)

namespace Flood
open NR15.Flag.Aux TF
variable [Fintype U] [Fintype L]
    {d : ChildrenAt z k → Ledger F N L}
    (r : Scene x A τ f pay Y g T z q k d)
    (ws : ∀ b : ChildrenAt z k, Physical x s (g+1) (z.hubs.hub b.val) W)
    {X : ∀ b, Fin (d b).n → Fin N → F}
    (arms : ∀ b : ChildrenAt z k, Under x (g+1) (z.hubs.hub b.val) s (d b) (X b))

local notation "pin₀" => (R.hub k)
local notation "step₀" => (Drain.before R p h)
local notation "left₀" => (step₀ pin₀)
local notation "right₀" => (p pin₀ + ((Prod.fst (h pin₀) : ℕ) : ℤ))

def inputs (d : ChildrenAt z k → Ledger F N L) (W : Fin N → Fin N → F)
    (X : ∀ b, Fin (d b).n → Fin N → F) (i : Cells d) :=
  extra (W (z.hubs.hub i.1.val)) (X i.1) i.2

def fare (z : Layer R p s h P) (k : H) (W : Fin N → Fin N → F) (i : Fin N) :=
  if i = R.hub k then 0 else adjustAt z k (Drain.before R p h i) (W i)

def pump (z : Layer R p s h P) (k : H) (W : Fin N → Fin N → F) (i : Fin N) :=
  z.L (W i) - fare z k W i • z.L (W (R.hub k))

theorem pump_read (E : (Fin N → F) →ₗ[F] V) :
    (E.comp (back z)) (pump z k W i) =
      E (W i) - fare z k W i • E (W pin₀) := by
  rw [LinearMap.comp_apply,pump,map_sub,map_smul,(Shadow.reverse z).2 _,(Shadow.reverse z).2 _,
    map_sub,map_smul]

include r ws
theorem upper (b : ChildrenAt z k) (m : z.hubs.ofAxis i = b.val) :
    Shadow.Copy z.hubs step₀ s b.val i (W i) :=
  Local.in_hub r.own r.sums r.calendar.outer (r.calendar.enters r.positive b).1
    (ws b i ((r.calendar.child r.positive b i).mpr m))
    ((r.calendar.child r.positive b i).mpr m)

theorem sample (m : R.ofAxis i = k) :
    Shadow.Copy R step₀ s k i (W i) := by
  let b : ChildrenAt z k := ⟨z.hubs.ofAxis i,(z.belongs i).trans m⟩
  have e := upper r ws b (i:=i) rfl
  exact ⟨upstairs b.prop e.here,e.color,e.shown⟩

theorem pivot : Shadow.Copy R step₀ s k pin₀ (W pin₀) := sample r ws (R.own _)

theorem paid (m : R.ofAxis i = k) (y : fare z k W i ≠ 0) :
    i ≠ pin₀ ∧ left₀ ≤ step₀ i ∧ step₀ i ≤ right₀ := by
  rw [fare] at y
  split at y
  · exact (y rfl).elim
  next u => exact ⟨u,pivot_paid z (sample r ws m).shown y⟩

theorem exit : Physical x s g pin₀ (pump z k W) := by
  intro i e
  have m := (r.calendar.slice.agrees r.positive.le).mp e
  refine Local.from_hub r.own r.sums r.calendar.slice r.positive.le ?_ m
  by_cases t : i = pin₀
  · subst i
    rw [pump,fare,ite_eq_left rfl,zero_smul,sub_zero]
    exact (pivot r ws).risen r.calendar.data.saved z
  rw [pump,fare,ite_eq_right t]
  exact Shadow.Copy.ascend (pivot r ws) r.calendar.data.saved (sample r ws m) m t z

include arms
theorem ready : Screen.Ready d (inputs d W X) := by
  have a (b : ChildrenAt z k) :=
    Under.in_hub r.own r.sums r.calendar.outer (r.calendar.enters r.positive b).1 (arms b)
  have h (b : ChildrenAt z k) := upper r ws b (z.hubs.own b.val)
  constructor
  · rintro ⟨b,_|j⟩
    · exact (h b).here
    exact (a b).here j
  · rintro ⟨b,_|j⟩
    · exact (h b).color
    exact (a b).hue j
  rintro ⟨b,_|j⟩
  · exact (h b).shown
  exact (a b).aligned j

end Flood
end NR15.Flag.Ordered

