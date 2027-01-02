import NR15.Flag.ShelfMap

/-! New addresses do not alias each other or any continuing wire. -/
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

include mounted r

theorem held_old (e : retained (b₁) o = true) :
    oldId (D₁) o < n := by
  rcases o with ⟨l,_|i⟩
  · simp [retained] at e
  exact (mounted l).stores.bound i

theorem limited (o : TF.Cells C) : number (D₁) θ₀ o < n+N := by
  change (if retained (b₁) o then oldId (D₁) o else n+(placeOf θ₀ o).val) < n + N
  split
  · exact (held_old r mounted ‹_›).trans_le (Nat.le_add_right _ _)
  exact Nat.add_lt_add_left (Fin.isLt _) n

include c best light
theorem distinct : Function.Injective (number (D₁) θ₀) := by
  intro i j u
  unfold number at u
  split at u <;> rename_i p <;> split at u <;> rename_i q
  · have m := (held_same r c p best).trans (held_same r c q best).symm
    rcases i with ⟨l,_|a⟩
    · simp [retained] at p
    rcases j with ⟨d,_|h⟩
    · simp [retained] at q
    change l = d at m
    subst d
    have z := (mounted l).stores
    have len (i : Fin (C l).n) : i.val ∈ range (Bundle.count (fromBook (b₁) U₀ (name l)).1) :=
      mem_range.mpr (i.isLt.trans_eq z.len.symm)
    exact congrArg (fun i : Fin (C l).n => (⟨l,some i⟩ : TF.Cells C))
      (Fin.ext (z.unique (len a) (len h) u))
  · exact ((held_old r mounted p).not_ge (u.symm ▸ (Nat.le_add_right n _))).elim
  · exact ((held_old r mounted q).not_ge (u ▸ (Nat.le_add_right n _))).elim
  exact (assign_actual r c mounted light).inj (Fin.ext (Nat.add_left_cancel u))

end Bottom
end NR15.Flag.Ordered
