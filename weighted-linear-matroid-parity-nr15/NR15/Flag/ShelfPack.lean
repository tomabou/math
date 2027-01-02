import NR15.Flag.ShelfNumber

/-! Re-keying does not modify immutable tags, wages or colors. -/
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

include r mounted

theorem tabAt (l : ↥(TF.Children z k)) (j : Fin (C l).n) :
    Bundle.name (stand (D₁) (name l)) j.val = number (D₁) θ₀ ⟨l,some j⟩ := by
  have t : j.val < sizeOfCard (D₁) (name l) := j.isLt.trans_eq (mounted l).stores.len.symm
  change tab 0 _ (tagAt (D₁) (name l)) j.val = _
  rw [tab_in _ _ t]
  have e : (cardAt (D₁) (name l)).2 j.val = (placeOf θ₀ ⟨l,some j⟩).val :=
    (mounted l).pos.exact_pos _
  rw [tagAt,e]
  simp only [number,retained,Option.isSome_some,Bool.and_true]
  rfl

include light c best
theorem carries (l : ↥(TF.Children z k)) :
    Bundle.Resides (C l) (stand (D₁) (name l)) Fin.val Z (n+N) (amount r a z k W l) := by
  have y := (mounted l).stores
  refine ⟨⟨y.len,?_,y.color,y.price⟩,?_,?_⟩
  · intro i u j v m
    have f (i : ℕ) (h : i ∈ range (Bundle.count (stand (D₁) (name l)))) : i < (C l).n :=
      (mem_range.mp h).trans_eq y.len
    rw [tabAt r mounted l ⟨i,f _ u⟩,tabAt r mounted l ⟨j,f _ v⟩] at m
    have e := distinct r light c mounted best m
    exact congrArg Fin.val (Option.some.inj (eq_of_heq (Sigma.mk.inj e).2))
  · intro i;rw [tabAt r mounted]
    exact limited r mounted _
  intro i
  exact (y.trace i).grow (fun _ _ => rfl) (Nat.le_add_right _ _) le_rfl

end Bottom
end NR15.Flag.Ordered
