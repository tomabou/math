import NR15.Flag.ShelfFrame

/-! Reassemble the physical permutation across the whole core. -/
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i : Fin N}


open NR15.Root Submodule
variable {K : Type} {τ : Reprice.Task K N}
    {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
    {Q : H → Tagged F (Fin N) (Fin m)}


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)} (r : Profile M x τ f)



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom
variable (c : Bottom r.sound a A τ f pay y T z q k)
    {b l : ↥(TF.Children z k)} {a' : Fold.Slot x}
    [Fintype U] {W : Fold.Slot x → ℕ} {U₀ : Mem Card}
    (children : ∀ a', Fold.Child r.sound a a' →
      Available x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a'))
local notation "b₁" => (Prod.mk M (Fin.val a))

variable {C : ↥(TF.Children z k) → Ledger F N (Fin m)}
    {θ₀ : ∀ l, (C l).Slot → Fin N} 
    (mounted : ∀ l, Manifest x y s (Fold.bot a+1) (tip l) (C l)
      (fromBook (M,a.val) U₀ (name l)) Z n (amount r a z k W l) (θ₀ l))
    (best : Best r.sound a z k b)
    {o : TF.Cells C}
local notation "D₁" => ((M,a.val),n,U₀)

def placeOf (θ : ∀ l, (C l).Slot → Fin N) (o : TF.Cells C) := θ o.1 o.2
def retained (w : Place F) (o : TF.Cells C) :=
  held w (name o.1) && o.2.isSome
def oldId (u : Station F) (o : TF.Cells C) :=
  extra 0 (fun j : Fin (C o.1).n => Bundle.name (prior u (name o.1)) j.val) o.2
def number (u : Station F) (θ : ∀ l, (C l).Slot → Fin N) (o : TF.Cells C) :=
  if retained u.1 o then oldId u o else u.2.1 + (placeOf θ o).val

include c r mounted

theorem situate (o : TF.Cells C) :
    z.hubs.ofAxis (placeOf θ₀ o) = o.1.val :=
  (c.u.child c.room o.1 _).mp ((mounted o.1).pos.inside _)

theorem assign_actual (dye : Paint x s) : Assignment C (placeOf θ₀) := by
  have h := assign r c (fun l => (mounted l).valid)
  obtain ⟨v,q⟩ := h
  have own (o : TF.Cells C) := situate r c mounted o
  have bound (o : TF.Cells C) : placeOf θ₀ o ∈ Fold.Core r.sound a :=
    (mem_filter.mp ((c.cell o.1).mpr (own o))).1
  have inj : Function.Injective (placeOf θ₀) := by
    rintro ⟨j,i⟩ ⟨l,a⟩ m
    have e : j = l := Subtype.ext ((own ⟨j,i⟩).symm.trans
      ((congrArg z.hubs.ofAxis m).trans (own ⟨l,a⟩)))
    subst l
    exact congrArg (Sigma.mk j) ((mounted j).pos.inj m)
  refine ⟨inj,?_,own,?_⟩
  · have y : univ.image (placeOf θ₀) = Fold.Core r.sound a := by
      apply Finset.eq_of_subset_of_card_le
      · intro j h; obtain ⟨l,_,rfl⟩ := mem_image.mp h; exact bound _
      rw [card_image_of_injective _ inj,card_univ,q.size r c]
    intro i m
    have b := c.site.mpr m
    rw [← y,mem_image] at b
    exact ⟨b.choose,b.choose_spec.2⟩
  rintro ⟨l,_|j⟩
  · exact congrArg s (mounted l).pos.pivot
  exact (dye _).trans ((mounted l).pos.color _).symm

omit mounted in
theorem held_same (h : retained (b₁) o = true) (best : Best r.sound a z k b) : o.1 = b := by
  obtain ⟨a',m,y⟩ := (held_eq r c).mp (Bool.and_eq_true _ _ |>.mp h).1
  exact unique (y.symm.trans (best.2 _ m))

end Bottom
end NR15.Flag.Ordered
