import NR15.Flag.AuxComplete
import NR15.Flag.WarmRigid
import NR15.Flag.WarmWage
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

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)



include r r'
theorem rigid
    (c : Corresponds x y σ (R.hub k,g) (R'.hub k',g'))
    (hp : R'.hub k' = σ (R.hub k))
    (inj : Set.InjOn σ (region x (R.hub k,g)))
    (paint : ∀ i ∈ region x (R.hub k,g), s' (σ i) = s i)
    (rate : Slice.wage x g (R.hub k).val = Slice.wage y g' (σ (R.hub k)).val)
    (scalar : ∀ i ∈ region x (R.hub k,g),
      Slice.scalar x g i.val = Slice.scalar y g' (σ i).val) :
    Rigid z k z' k' σ (c.align r.below r'.below inj) := by
  have rel := relation r r' c hp inj paint
  refine ⟨rel,?_,?_⟩
  · intro i m
    have b := (r.below.space i).mpr m
    have e := scalar i b
    have t : g < Level.depth x i.val := r.below.below i b
    have t' : g' < Level.depth y (σ i).val := r'.below.below _ (c.enter b)
    rw [r.calendar.slice.coeff r.calendar.data z t,
      r'.calendar.slice.coeff r'.calendar.data z' t'] at e
    exact e.symm
  rw [← hp,r.calendar.slice.price r.positive.le r.sums r.own,
    r'.calendar.slice.price r'.positive.le r'.sums r'.own] at rate
  have e := rel.rate (R.hub k) (R.own k)
  rw [← hp] at e
  simp only [Drain.before,Wedge.home,Hubs.own,adjust,ite_true] at e
  omega

open NR15.Tier
variable {j₀ : Fold.Slot x} {j₁ : Fold.Slot y}
    {p₀ : Level.Sound N x} {p₁ : Level.Sound M y} {l : Log} {hit : Set (Fin N)}
    (g₀ : Growing N x 0) (a₁ : Retained x y l σ hit)
    (v : Ridge.Lift p₀ p₁ l σ j₀ j₁)
    (shade : ∀ i, Aux.survives x l i → s' (σ i) = s i)

include g₀ a₁ v shade
theorem rigid_bottom (pin : R.hub k = Fold.hub p₀ j₀)
    (pin' : R'.hub k' = Fold.hub p₁ j₁)
    (time : g = Fold.bot j₀) (time' : g' = Fold.bot j₁) :
    ∃ I, Rigid z k z' k' σ I := by
  have c := v.ends p₀ p₁ g₀ a₁
  rw [← pin,← pin',← time,← time'] at c
  have inside : region x (R.hub k,g) = Fold.Core p₀ j₀ := by rw [pin,time];rfl
  have s : Set.InjOn σ (region x (R.hub k,g)) := by
    rw [inside]
    exact (v.inj p₀ p₁ g₀ a₁).mono (fun _ m => Fold.shrink p₀ j₀ m)
  refine ⟨_,rigid r r' c (by rw [pin,pin'];exact v.pin) s ?_ ?_ ?_⟩
  · intro i m
    rw [inside] at m
    exact shade _ (v.survives p₀ p₁ g₀ a₁ (Fold.shrink p₀ j₀ m))
  · rw [time,time',pin]
    exact v.bottom_wage p₀ p₁ g₀ a₁ (Fold.bottom p₀ j₀)
  intro i m
  rw [inside] at m
  rw [time,time']
  exact v.bottom_coeff p₀ p₁ g₀ a₁ m

end NR15.Flag.Aux
