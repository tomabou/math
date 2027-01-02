import NR15.Flag.ManifestTiny

/-! Obtain the original packet for a child. The dummy slot index 0
is reserved for a true two-endpoint leaf. -/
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

def fromBook (w : Place F) (U₀ : Mem Card) (i : ℕ) :=
  let j := lowerAt w i
  if j = 0 then tiny w.1 (depth w+1) i else U₀ (j-1)

def part (w : Place F) (j : ℕ) (W : ℕ → ℕ) :=
  let i := lowerAt w j
  if i = 0 then 0 else W (i-1)

def amount (_r : Profile M x τ f) (a : Fold.Slot x)
    (z : Layer R p s h P) (k : H) (W : Fold.Slot x → ℕ) (l : ↥(TF.Children z k)) :=
  part (M,a.val) (name l) (fun j => if h : j < (Level.directory x).1 then W ⟨j,h⟩ else 0)

include c r

theorem index (d₀ : Fold.Child r.sound a a')
    (t : Fold.hub r.sound a' = tip l) :
    lowerAt (b₁) (name l) = a'.val+1 :=
  (r.valid.select _ _ (c.identity l) _).mpr ⟨d₀,(c.align d₀ t).mpr (z.hubs.own _)⟩

theorem leaves_only (h : ¬z.hubs.Broad l.val) :
    lowerAt (b₁) (name l) = 0 := by
  apply (r.valid.zero _ _ (c.identity l)).mpr
  rintro ⟨a',d₀,t⟩
  have y := Fold.in_body.mp t
  rw [d₀.1] at y
  exact h (c.large d₀ (Level.separate y (c.u.enters c.room l)))

theorem amount_zero (h : ¬z.hubs.Broad l.val) : amount r a z k W l = 0 := by
  unfold amount part
  rw [leaves_only r c h]
  rfl

theorem amount_eq (d₀ : Fold.Child r.sound a a')
    (t : Fold.hub r.sound a' = tip l) :
    amount r a z k W l = W a' := by
  simp only [amount,part,index r c d₀ t,Nat.succ_ne_zero,if_false,add_tsub_cancel_right,
    dite_eq_left a'.isLt]

end Bottom
end NR15.Flag.Ordered
