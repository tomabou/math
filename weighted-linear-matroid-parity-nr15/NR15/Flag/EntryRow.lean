import NR15.Flag.EntryLight

/-! One probe is sufficient on the entering light coordinates,
the previous packet and one physical hub. -/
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


variable {ξ : Fold.Slot x → BasisAt F N} {γ : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N}
    (printed : ∀ a', Fold.Child r.sound a a' →
      Printed x y s (Fold.top a') (Fold.hub r.sound a') (U₀ a'.val) Z n (W a') (ξ a') (γ a'))

variable (link : ∀ l, Matches r.sound a ξ γ l (C l) (θ₀ l)
      (fromBook (M,a.val) U₀ (name l)))
    (past : Frontier r.sound a ξ ψ)

def Needs (x : Cabinet F) (u : Bool) (i : Fin N) := u = false ∨ i.val < Level.count x

structure Reads (b₀ : Level.Sound N x) (a : Fold.Slot x) (n : ℕ)
    (ξ : Fold.Slot x → BasisAt F N) (γ : Fold.Slot x → TagAt N) (ψ : BasisAt F N)
    (u : Bool) (φ : Dual F (Fin N → F)) (Y : Mem F) : Prop where
  light : ∀ i ∈ Fold.Light b₀ a, Needs x u i → Y (n+i.val) = φ (ψ i)
  hub : ∀ a', Fold.Heavy b₀ a a' → Needs x u (Fold.hub b₀ a') →
    Y (n+(Fold.hub b₀ a').val) = φ (axis F (Fold.hub b₀ a'))
  arms : ∀ a', Fold.Heavy b₀ a a' → ∀ i ∈ Fold.Body b₀ a', i ≠ Fold.hub b₀ a' →
    Needs x u i → Y (γ a' i) = φ (ξ a' i)

variable {Y : Mem F} {u₁ : Bool} {φ : Dual F (Fin N → F)}
include r c light mounted

theorem dark_iff (o : TF.Cells C) :
    TF.charcoal C o = true ↔ (placeOf θ₀ o).val < Level.count x := by
  change decide (TF.tones C o = 1) = true ↔ _
  rw [← (assign_actual r c mounted light).hue,light _]
  simp [TF.tone]

include link past
theorem values (h : Reads r.sound a n ξ γ ψ u₁ φ Y) (o : TF.Cells C)
    (v : u₁ = false ∨ TF.charcoal C o = true) :
    Y (number (D₁) θ₀ o) = φ (TF.coords C o) := by
  have b : Needs x u₁ (placeOf θ₀ o) := v.imp_right (dark_iff r light c mounted o).mp
  by_cases t : held (b₁) (name o.1) = true
  · obtain ⟨a',g,f⟩ := (held_eq r c).mp t
    rcases o with ⟨l,_|j⟩
    · have p : placeOf θ₀ (⟨l,none⟩ : TF.Cells C) = Fold.hub r.sound a' :=
        (mounted l).pos.pivot.trans f.symm
      rw [p] at b
      simp only [number,retained,Option.isSome_none,Bool.and_false,Bool.false_eq_true,ite_false]
      change Y (n+(placeOf θ₀ (⟨l,none⟩ : TF.Cells C)).val) = φ (axis F (tip l))
      rw [p,← show Fold.hub r.sound a' = tip l from f]
      exact h.hub _ g b
    have p : Fold.hub r.sound a' = tip l := f
    have m : θ₀ l (some j) ∈ Fold.Body r.sound a' :=
      (c.align g.1 p).mpr (situate r c mounted ⟨l,some j⟩)
    have y := h.arms a' g _ m ((mounted l).pos.away j |>.trans_eq p.symm) b
    have q := (link l).1 _ g.1 p
    rw [q.1,q.2] at y
    have v : retained (b₁) (⟨l,some j⟩ : TF.Cells C) = true :=
      Bool.and_eq_true _ _ |>.mpr ⟨t,rfl⟩
    rw [number,ite_eq_left v]
    exact y
  obtain ⟨e,f⟩ := default_wire r c mounted link past t
  have p : retained (b₁) o ≠ true := fun e => t (Bool.and_eq_true _ _ |>.mp e).1
  rw [number,ite_eq_right p,← f]
  exact h.light _ e b

end Bottom
end NR15.Flag.Ordered
