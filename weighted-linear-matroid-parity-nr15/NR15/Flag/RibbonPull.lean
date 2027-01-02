import NR15.Flag.RibbonTrip
/-! The operation on an inherited arm has one scalar, one
pivot and no secondary transfer. -/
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


namespace Pale
open TF
variable {V : Type} [AddCommGroup V] [Module F V]
    {B : Wedge.Form F V} {E : ℕ → (Fin N → F) →ₗ[F] V}
    {d₀ : Ledger F N L} {W : Fin d₀.n → V} {p₀ : ℤ}
    {a : Fold.Slot x} {b₀ : Level.Sound N x}
    (o : Level.Own x N) (sum : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))
    (u : Release x A τ f pay Y g T z q)
    (start : Fold.top a ≤ g) (stop : g < Fold.bot a) (here : R.hub k = Fold.hub b₀ a)
    {b : ↥(TF.Children z k)} (stays : z.hubs.hub b.val = R.hub k)
    (pass : E g = (E (g+1)).comp (Shadow.back z))
    (free : ∀ j, d₀.column j (R.hub k) = 0)


open Fold.Wave
variable {t : ℕ}



variable {X X₀ : Fin N → F} {r b : ℤ}

def probe (x : Cabinet F) (g t : ℕ) (j : Fin N) := Probe.row N (atPos x g t j)

def cap (x : Cabinet F) (g t : ℕ) (j : Fin N) :=
  2*wageOn N x g j - wageOn N x t j

def debit (x : Cabinet F) (g t : ℕ) (j : Fin N) (b : ℤ) (X : Fin N → F) :=
  if b ≤ cap x g t j then probe x g t j X else 0

def carry (x : Cabinet F) (g t : ℕ) (j : Fin N) (b : ℤ) (X : Fin N → F) :=
  X + (probe x g t j X - X j - debit x g t j b X) • axis F j

theorem carry_off (m : i ≠ j) : carry x g t j b X i = X i := by
  simp [carry,axis,m]

theorem carry_at : carry x g t j b X j =
    if b ≤ cap x g t j then 0 else probe x g t j X := by
  simp only [carry,Pi.add_apply,Pi.smul_apply,smul_eq_mul,axis,
    Pi.single_eq_same,mul_one,debit]
  split <;> abel

variable (a₀ : Travel x s E g t j j) (v : ∀ i, X i ≠ 0 → Travel x s E g t j i)

theorem Travel.weight (a : Travel x s E g t j i) :
    probe x g t j (axis F i) = axis F i j + shear x g t i := by
  rw [probe,Probe.axisAt]
  by_cases h : i = j
  · rw [a.clean h]
    simp [h,atPos,axis]
  simp [atPos,axis,Ne.symm h,shear,Fin.val_inj]

include v in
theorem load :
    E g X = E t X - (probe x g t j X - X j) • E t (axis F j) := by
  let f := probe x g t j - coord F j
  let T := E t - f.smulRight (E t (axis F j))
  change E g X = T X
  rw [← Hubs.columns X,map_sum,map_sum]
  apply sum_congr rfl
  intro i _
  by_cases e : X i = 0
  · simp [e]
  rw [map_smul,map_smul]
  have h := v i e
  simp only [T,f,LinearMap.sub_apply,LinearMap.smulRight_apply,h.weight,show coord F j (axis F i) = axis F i j from rfl,
    add_sub_cancel_left,h.base]

include v in
theorem paid
    (p : Shadow.Below (wageOn N x t) b X X₀) (h : solid s r X)
    (nz : probe x g t j X ≠ 0) :
    wageOn N x t j ≤ b ∧ s j = r := by
  obtain ⟨i,a,e⟩ := supports nz
  have m := v i a
  by_cases d : i = j
  · subst i
    exact ⟨p.bound j a,h j a⟩
  rw [m.weight] at e
  have n := m.fair (by simpa [axis,Ne.symm d] using e)
  exact ⟨n.2.trans (p.bound _ a),n.1.trans (h _ a)⟩

include v a₀ in
theorem carry_pull :
    E g (carry x g t j b X) =
      E t X - debit x g t j b X • E t (axis F j) := by
  rw [carry,map_add,map_smul,load v,a₀.hub]
  simp only [sub_smul]
  abel

end Pale
end NR15.Flag.Ordered

