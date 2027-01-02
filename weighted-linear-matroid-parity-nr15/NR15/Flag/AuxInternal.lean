import NR15.Flag.AuxReduced

/-! Tag-independent descriptions of the leading functional and
the projected equality pairing. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ} {a : Node N}

abbrev restrictedForm (z : Layer R p s h P) (k : H) :=
  restricted (contact z) (trial z k) (axis F (R.hub k))

theorem Boundary.exact_pair (b : Boundary x a z k) (u : i ∈ region x a)
    (v : j ∈ region x a) :
    (restrictedForm z k).val (axis F i) (axis F j) = internal x a i j := by
  rw [restrictedForm,restricted_at,← b.pin,internal]
  split
  next m =>
    rw [b.erase u v m,(contact z).skew (axis F i) (axis F a.1),mul_neg,
      b.erase v u ((add_comm ..).trans m),contact_axis,← b.cost _ u,← b.cost _ v,
      ite_eq_left m,projected,b.pair _ u _ v,b.pair _ b.site _ v,b.pair _ u _ b.site,
      z.K_alt.entry i a.1,mul_neg]
  next m =>
    have h (l r : Fin N) (l₀ : l ∈ region x a) (r₀ : r ∈ region x a)
        (t : lowerFee x a l + lowerFee x a r ≠ 0) :
        trial z k (axis F l) * (contact z).val (axis F a.1) (axis F r) = 0 := by
      rw [← b.exact_read l₀,sample,contact_axis,← b.cost _ b.site,← b.cost _ r₀]
      split
      next g => rw [g,ite_eq_right t,mul_zero]
      rw [zero_mul]
    rw [h i j u v m,(contact z).skew (axis F i) (axis F a.1),mul_neg,
      h j i v u (by rw [add_comm];exact m),contact_axis,← b.cost _ u,← b.cost _ v,
      ite_eq_right m,sub_zero,neg_zero,sub_zero]

variable {M : ℕ} {σ : Fin N → Fin M} {y : Cabinet F} {d : Node M}
    (c : Corresponds x y σ a d)

include c in
theorem Corresponds.enter (u : i ∈ region x a) : σ i ∈ region y d := by
  rw [← c.space];exact mem_image_of_mem _ u

include c in
theorem Corresponds.internal_at (u : i ∈ region x a) (v : j ∈ region x a) :
    internal y d (σ i) (σ j) = internal x a i j := by
  rw [internal,internal,← c.rate _ u,← c.rate _ v]
  split
  next t => rw [c.reduced _ u _ v t]
  rfl

include c in
theorem Corresponds.sample_at (p : d.1 = σ a.1) (t : a.1 ∈ region x a)
    (u : i ∈ region x a) : sample y d (σ i) = sample x a i := by
  rw [sample,sample,p,← c.rate _ t,← c.rate _ u]
  split
  next h => rw [c.trial _ u h.symm]
  rfl

end NR15.Flag.Aux
