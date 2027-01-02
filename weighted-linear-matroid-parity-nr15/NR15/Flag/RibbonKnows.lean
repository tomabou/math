import NR15.Flag.RibbonFilter
/-! Black-column contact rows determine the masked entries of
the compressed batch. -/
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
variable {a : Fold.Slot x} {b₀ : Level.Sound N x} {I : Ids}
  (u : Release x A τ f pay y g T z q)
  (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
  {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
  {l : ↥(TF.Children z k)} (gone : l ≠ b)
  (z₀ : Layout b₀ a I)
  [Fintype U]
  {e : ↥(TF.Children z k) → Ledger F N (Fin m)}
  {d₀ : Ledger F N (Fin m)}


variable {V : Batch.Input F} {src : ℕ → Fin m} {n : ℕ}
  (little : ∀ l : ↥(TF.Children z k), l ≠ b →
      Dyad M x s (g+1) (z.hubs.hub l.val) (e l))


namespace Slip


open Bundle NR15.Flag.Numerical

variable {X : ArrayIn F}
  (st : Bundle.Stores d₀ X.2.1.1)
  (base : ∀ i : Fin d₀.n, Bundle.name X.2.1.1 i.val < X.2.1.2)
  {l : Fin d₀.n} (dark : d₀.tint l = 1)
  {j₀ k₀ : ℕ}


variable {V₀ : Type} [AddCommGroup V₀] [Module F V₀]
    {E : ℕ → (Fin N → F) →ₗ[F] V₀}
    {B : Wedge.Form F V₀}
    {W : Fin d₀.n → V₀}

def Knows (B : Wedge.Form F V₀) (E : ℕ → (Fin N → F) →ₗ[F] V₀)
    (d₀ : Ledger F N (Fin m)) (W : Fin d₀.n → V₀) (X : ArrayIn F) :=
  ∀ t < X.1.2.2.1, ∀ l : Fin d₀.n, d₀.tint l = 1 →
    ∀ u, u = left X.1 t ∨ u = right X.1 t →
    X.2.2.1 u (name X.2.1.1 l.val) =
      B.val (W l) (E (step X.1 t) (Batch.axisAt F N u))

variable (known : Knows B E d₀ W X)
    (ticket : X.1 = (clear M,a.val,I))
    (a₀ : Layout r.sound a I)

include st base known in
theorem measure (h : j₀ < X.1.2.2.1) :
    Measured B d₀ (low X.1) (prices X.1 j₀).1 W X.2.1 (item (project X) j₀).1
      (E (step X.1 j₀) (Batch.axisAt F N (left X.1 j₀)))
      (E (step X.1 j₀) (Batch.axisAt F N (right X.1 j₀)))
      (prices X.1 j₀).2.1 (prices X.1 j₀).2.2 := by
  constructor
  intro j b
  have v : 3*j₀+2 < total X.1 := by unfold total;omega
  have c := exact_at st base b (show 3*j₀ < total X.1 by omega)
  have z := exact_at st base b (show 3*j₀+1 < total X.1 by omega)
  have k := exact_at st base b v
  simp only [show 3*j₀%3=0 by omega,if_true] at c
  simp only [pairPrice,side,show (3*j₀+1)%3=1 by omega,
    show (3*j₀+1)/3=j₀ by omega,if_true,Nat.one_ne_zero,if_false,
    known _ h j b _ (.inl rfl)] at z
  simp only [pairPrice,side,show (3*j₀+2)%3=2 by omega,
    show (3*j₀+2)/3=j₀ by omega,show (2:ℕ) ≠ 1 by decide,
    show (2:ℕ) ≠ 0 by decide,if_false,known _ h j b _ (.inr rfl)] at k
  exact ⟨c,z,k⟩

include r st base known ticket a₀ in
theorem sent : Sent x r.sound a I B E d₀ W (draft X) := by
  intro j i w
  have m : j.val < X.1.2.2.1 := by rw [ticket]; exact j.isLt
  have y := measure st base known m
  have k : step X.1 j.val = Fold.gate r.sound a i := by
    rw [ticket]
    exact (pair (X:=((M,a.val,I),X.2)) r rfl j i w a₀).2.2.2
  rw [k] at y
  rw [draft,row (X:=project X) m]
  exact y

end Slip
end Pale
end NR15.Flag.Ordered

