import NR15.Flag.ShelfPack

/-! Assemble an exact deck source on the translated physical names. -/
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

include r light c mounted best

theorem ready_row :
    Deck.Source C (TF.colorAt z k) (TF.feeAt z k) name (number (D₁) θ₀) (rows (D₁)) := by
  refine ⟨distinguish,listed r c,distinct r light c mounted best,?_,?_,?_,?_,?_⟩
  · intro l
    rw [row_at r c]
    change n+name l = (if held (b₁) (name l) && false then _ else n+(θ₀ l none).val)
    rw [(mounted l).pos.pivot]
    simp [name]
  · intro l
    rw [row_at r c]
    change decide ((tip l).val < Level.count (Fold.Panel.cabinet M)) = decide (s (tip l) = 1)
    rw [r.same,Fold.thin_count,light (tip l)]
    cases u : decide ((tip l).val < Level.count x) <;> simp [u,TF.tone]
  · intro l
    rw [row_at r c]
    change Slice.wage (Fold.Panel.cabinet M) (depth (b₁)+1) (tip l).val = _
    rw [r.same,Fold.thin_wage,depth_at r c]
    exact c.u.outer.price (c.u.enters c.room l).1 r.sums r.sound.own
  · intro l; rw [row_at r c]
    exact (carries r light c mounted best l).toStores
  intro l j; rw [row_at r c]
  exact tabAt r mounted l j

theorem row_tokens (l : ↥(TF.Children z k)) :
    Bundle.Resides (C l) (Deck.row (rows (D₁)) (name l)).2 Fin.val Z (n+N) (amount r a z k W l) := by
  rw [row_at r c]
  exact carries r light c mounted best l

end Bottom
end NR15.Flag.Ordered
