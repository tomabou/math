import NR15.Flag.PriceBend

/-! Translation of local branch prices by the length below the
current layer. On a positive extension, the pivot moves strictly.
This argument allows the pivot to lie on either side of the cut. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Price
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Flag.Ordered NR15.Root.Tags Pf.Tag.Setting NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i : Fin N}
  {C : Type} {o : C → z.Tops} {v : C → Fin N → F}
  {labels : C → Finset L} {pay : L → ℤ} {own : z.Tops → Set L}

local notation "P₀" => Drain.before R p h
local notation "α₀" => Drain.before R p h (R.hub k)

variable {Q : H → Tagged F (Fin N) L} {B : Finset L}
  {u : Fin N → Fin N → F}

variable {w : z.Tops} (saved : Loaded R s p h P) (odd : ∀ i, s i % 2 = 1)
    (forgetful : (fun i => forget (q i)) = z.parts)
    {B' : Finset L}
    (x : Leg (Recover.restore z.split q z.boss P) R.hub k B)
    (y : Leg q z.hubs.hub w B')

local notation "D₁" => ((Prod.fst (h (R.hub k)) : ℕ) : ℤ)
local notation "β₀" => Drain.before R p h (z.hubs.hub w)
local notation "T₁" => Heavy.update (contact z) (trial z k) (z.hubs.hub w)
local notation "X" => response (coord F (R.hub k)) x.value
local notation "Y" => response (coord F (z.hubs.hub w)) y.value


include saved odd forgetful in
theorem physical {b : F} (pos : active R h k)
    (e : X = z.L₀ (T₁ (b • 1) Y)) (t : ℤ) :
    Move (β₀ + t) (weight P₀ y + t)
      (p (R.hub k) + (t + D₁)) (weight p x + (t + D₁)) (α₀ + t) := by
  have r : (fun i => forget (Recover.restore z.split q z.boss P i)) = P := by
    apply forget_restore
    rw [forgetful]
    exact z.backed
  obtain ⟨a,n⟩ := local_at x (saved.shape odd) r
  have v := live x
  rw [e,shearOut z _ a n] at v
  have l := lower_price saved _ a n
  have s := upper_price (p:=p) (h:=h) (R:=R) k
  have u := split (term (z.loaded.shape odd) forgetful y) (price_trial z k) v
  change P₀ (point x) = weight p x + D₁ at l
  have b : 0 < D₁ := by unfold Drain.active at pos; omega
  refine ⟨by omega,?_⟩
  rcases u with ⟨m,t⟩|⟨m,t⟩
  · exact Or.inl ⟨by omega,by omega⟩
  exact Or.inr ⟨by omega,by omega⟩

end NR15.Flag.Price

