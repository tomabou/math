import NR15.Flag.RibbonAds
import NR15.Flag.RibbonRange

/-! Proof-only record of all white layers in a compressed run.
The data needed for replay are stored separately. -/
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


namespace Pale
open TF NR15.Flag.Aux

inductive Addition (M : Fold.Panel F) (x : Cabinet F)
    (A : Matrix (Fin N) (Fin N) F) (τ : Reprice.Task K N)
    (f : Fin m → K) (pay : Fin m → ℤ) (s : Fin N → ℤ)
    (y : Publication F N (Fin m)) (g : ℕ) :
    Fin N → Ledger F N (Fin m) → Ledger F N (Fin m) → Prop
  | add {U H : Type} [Fintype U] {D : Skew.Family F (Fin N) U}
      {R : Hubs D H} {p : Fin N → ℤ} {h : Fin N → Pile F}
      {P : H → FamilyOut F (Fin N)} {T : Set H}
      {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
      {k : H} {b : ChildrenAt z k}
      {e : ChildrenAt z k → Ledger F N (Fin m)}
      {π : ChildrenAt z k → ℕ} {n : ℕ}
      (a : Scene x A τ f pay y g T z q k e)
      (d : ∀ l, l ≠ b → Dyad M x s (g+1) (childAt z k l) (e l))
      (v : Ivory.Sane e b π n)
      (w : Agenda e b π n)
      (sized : (e b).n ≤ n)
      (order : ∀ j, (w.main j).val = n - (e b).n + j.val) :
      Addition M x A τ f pay s y g (R.hub k) (e b) w.result

inductive Roll (M : Fold.Panel F) (x : Cabinet F)
    (A : Matrix (Fin N) (Fin N) F) (τ : Reprice.Task K N)
    (f : Fin m → K) (pay : Fin m → ℤ) (s : Fin N → ℤ)
    (y : Publication F N (Fin m)) (i : Fin N) (t : ℕ)
    (d₀ : Ledger F N (Fin m)) : ℕ → Ledger F N (Fin m) → Prop
  | ready : Roll M x A τ f pay s y i t d₀ t d₀
  | more {g : ℕ} {c d : Ledger F N (Fin m)}
      (first : Roll M x A τ f pay s y i t d₀ (g+1) c)
      (next : Addition M x A τ f pay s y g i c d) :
      Roll M x A τ f pay s y i t d₀ g d

theorem Roll.check {d₀ : Ledger F N (Fin m)}
    (v : Roll M x A τ f pay s y i t d₀ g d)
    (h : AtCell x y s t i d₀) : AtCell x y s g i d := by
  cases v with
  | ready => exact h
  | more _ next =>
    cases next with
    | add a _ v w _ _ => exact v.post a w

end Pale
end NR15.Flag.Ordered

