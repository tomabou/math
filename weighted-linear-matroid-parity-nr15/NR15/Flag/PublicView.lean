import NR15.Flag.Publication

/-! Characterization of a ledger independent of the types used to
present its layer. A released ledger can be inserted at its parent's
level without any change of basis. -/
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


open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {j : Fin N}



variable {y : Publication F N L} {d : Ledger F N L}
  (u : Release x A τ f pay y g T z q)
  (own : Level.Own x N)
  (sums : ∀ i : Fin N, Pile.Sums i.val (x.2 i.val))


def wageOn (N : ℕ) (x : Cabinet F) (g : ℕ) (i : Fin N) := Slice.wage x g i.val

structure AtCell (x : Cabinet F) (y : Publication F N L) (s : Fin N → ℤ)
    (g : ℕ) (i : Fin N) (d : Ledger F N L) : Prop where
  resident : i ∈ Level.cell x g i
  valid : d.Valid (y g i) i (wageOn N x g) s
  ranked : d.Ranked (y g i) i
  zone : ∀ l j, d.column l j ≠ 0 → j ∈ Level.cell x g i

variable (b : Slice x g R p h)
    (eq : ∀ i, y g i = Q (R.ofAxis i))
    (c : Calendar A τ f pay s R p h P T Q)

include b eq own sums
omit c in
theorem AtCell.retrieve (w : AtCell x y s g (R.hub k) d) :
    d.Valid (Q k) (R.hub k) p s ∧ d.Ranked (Q k) (R.hub k) := by
  have r := w.ranked
  have v := w.valid
  rw [eq,R.own] at v r
  refine ⟨⟨v.pack,v.hues,?_⟩,r⟩
  intro l j h
  exact (b.price (w.zone _ _ h).1 sums own).symm.trans (v.prices _ _ h)

include c in
theorem Calendar.post [Fintype U] (t : g ≤ Level.depth x (R.hub k).val)
    (v : d.Valid (Q k) (R.hub k) p s)
    (r : d.Ranked (Q k) (R.hub k)) : AtCell x y s g (R.hub k) d := by
  have a := b.site (R.own k) t
  have z (l j) (u : d.column l j ≠ 0) : j ∈ Level.cell x g (R.hub k) := by
    rw [← b.cell (R.own k) t]
    exact (Ledger.inside (c.data.saved.shape c.data.odd) c.labels.1.forgetful v l j u).1
  refine ⟨a,?_,?_,z⟩
  · rw [eq,R.own]
    refine ⟨v.pack,v.hues,?_⟩
    intro l j h
    exact (b.price (z _ _ h).1 sums own).trans (v.prices _ _ h)
  rw [eq,R.own]; exact r

end NR15.Flag.Ordered

