import NR15.Flag.AuxScene

/-! Every change of main pivot numbering outside a retained
region preserves a valid reindexing for its child dictionary. -/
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

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ} {b : Node M}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')
    (c : Corresponds x y σ (R.hub k,g) (R'.hub k',g'))
    (hp : R'.hub k' = σ (R.hub k))
    (inj : Set.InjOn σ (region x (R.hub k,g)))
    (paint : ∀ i ∈ region x (R.hub k,g), s' (σ i) = s i)

variable {I : ChildrenAt z k ≃ ChildrenAt z' k'}

structure Relation (z : Layer R p s h P) (k : H)
    (z' : Layer R' p' s' h' P') (k' : H') (σ : Fin N → Fin M)
    (I : ChildrenAt z k ≃ ChildrenAt z' k') : Prop where
  pair : Paired z k z' k' σ
  inj : Set.InjOn σ (grove R k)
  onto : ∀ j ∈ grove R' k', ∃ i ∈ grove R k, σ i = j
  maps : ∀ i ∈ grove R k, σ i ∈ grove R' k'
  children : ∀ i ∈ grove R k, ∀ l : ChildrenAt z k, z.hubs.ofAxis i = l.val →
    z'.hubs.ofAxis (σ i) = (I l).val
  shade : ∀ i ∈ grove R k, s' (σ i) = s i
  rate : ∀ i ∈ grove R k, Drain.before R' p' h' (σ i) = Drain.before R p h i
  heads : ∀ i, childAt z' k' (I i) = σ (childAt z k i)

include r r' c hp inj paint in
theorem relation : Relation z k z' k' σ (c.align r.below r'.below inj) := by
  have l (i : Fin N) (e : i ∈ grove R k) : i ∈ region x (R.hub k,g) :=
    (r.below.space _).mpr e
  refine ⟨paired r.below.toBoundary r'.below.toBoundary c hp,
    fun i m j n => inj (l i m) (l j n),?_,
    fun i t => (r'.below.space _).mp (c.enter (l _ t)),?_,fun i t => paint i (l i t),?_,
    c.preserved r.below r'.below⟩
  · intro j t
    have e := (r'.below.space j).mpr t
    rw [← c.space] at e
    obtain ⟨i,p,v⟩ := mem_image.mp e
    exact ⟨i,(r.below.space _).mp p,v⟩
  · intro i t b u
    have m : b = r.below.branch i (l i t) := Subtype.ext u.symm
    subst b
    exact congrArg Subtype.val (c.pick r.below r'.below (l i t)).symm
  intro i t
  rw [← r'.below.cost _ (c.enter (l _ t)),← c.rate _ (l _ t),r.below.cost _ (l _ t)]

namespace Relation
variable {same : ∀ i, Cloned σ (d i) (d' (I i))}
    (a₀ : Relation z k z' k' σ I)

include r r' a₀

theorem link (same : ∀ i, Cloned σ (d i) (d' (I i))) :
    Replay d d' (reindex same) σ :=
  alignment same r.good r'.good a₀.heads r.inside a₀.inj a₀.shade a₀.rate

theorem mirror {u : ChildrenAt z k} (main : z.hubs.hub u.val = R.hub k) :
    Ivory.Mirror d d' u same := by
  have e := a₀.link r r' same
  refine ⟨e,main,?_,fun j => congrFun (e.initial a₀.pair r.inside) j,
    fun i j => congrFun (congrFun (e.matrix a₀.pair r.inside r.work r'.work) i) j⟩
  exact (a₀.heads u).trans ((congrArg σ main).trans a₀.pair.pin.symm)

end Relation
end NR15.Flag.Aux
