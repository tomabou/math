import NR15.Flag.PaleTogether
import NR15.Flag.PaleDyad
import NR15.Flag.PaleTwins
import NR15.Flag.PaleRefit
import NR15.Flag.RibbonRoll
import NR15.Flag.SlotWhole
import NR15.Flag.WarmServed
import NR15.Flag.WarmRevisit
import NR15.Flag.HarborFire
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
  {m : ℕ}
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) (Fin m)}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : (Fin m) → K} {pay : (Fin m) → ℤ}
  {Y : Publication F N (Fin m)}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {m' : ℕ}
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) (Fin m')}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : (Fin m') → K'} {pay' : (Fin m') → ℤ}
  {Y' : Publication F M (Fin m')}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N (Fin m)}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M (Fin m')}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']



open NR15.Tier NR53.Packing Ordered.Pale
variable {P₀ P₁ : Fold.Panel F} {code code' : Epoch.Codes}
    {e₀ : Ledger F N (Fin m)} {e₁ : Ledger F M (Fin m')}
    {w : Log} {hit : Set (Fin N)}
    (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')
    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k} {u' : ChildrenAt z' k'}
    {π : ChildrenAt z k → ℕ} {n : ℕ}
    (v : Relation z k z' k' σ I)
    (l : Ivory.Sane d u π n)
    (legs : Legs x w σ P₀ P₁ code code')
    (inside : ∀ i ∈ region x (R.hub k,g), Aux.survives x w i)
    (old : ∀ i, i ≠ u → Dyad P₀ x s (g+1) (childAt z k i) (d i))
    (new : ∀ i, i ≠ u' → Dyad P₁ y s' (g'+1) (childAt z' k' i) (d' i))
    (pin : z'.hubs.hub u'.val = R'.hub k')

variable {a : Fold.Slot x} {a' : Fold.Slot y}
    {p₀ : Level.Sound N x} {p₁ : Level.Sound M y}
    (y₀ : Profile P₁ y τ' f')
    (g₀ : Growing N x 0)
    (a₀ : Retained x y w σ hit)
    (step : Ridge.Lift p₀ p₁ w σ a a')
    (shade : ∀ i, Aux.survives x w i → s' (σ i) = s i)
    (cal : Begins y A' τ' f' pay' s' Y' 0)
    (dye : Paint y s')
    (start : Fold.top a ≤ g)
    (stop : g < Fold.bot a)
    (atTime : Fold.top a + g' = Fold.top a' + g)

local notation "hub₀" => (Fold.hub p₀ a)
local notation "hub₁" => (Fold.hub p₁ a')
include y₀ g₀ a₀ step shade cal dye start stop atTime legs

include r l old
theorem Ivory.arrange
    (pin : R.hub k = hub₀)
    (next : AtCell y Y' s' (g'+1) hub₁ e₁)
    (same : Cloned σ (d u) e₁)
    (labels : Agreed Fin.val Fin.val (d u) e₁)
    (plan : Agenda d u π n)
    (sized : (d u).n ≤ n)
    (ord : ∀ j, (plan.main j).val = n - (d u).n + j.val) :
    ∃ e', Addition P₁ y A' τ' f' pay' s' Y' g' hub₁ e₁ e' ∧
      AtCell y Y' s' g' hub₁ e' ∧ Cloned σ plan.result e' ∧
      Agreed Fin.val Fin.val plan.result e' := by
  have place : Fold.top a' ≤ g' := by omega
  have below : g' < Fold.bot a' := by have := step.length p₀ p₁;omega
  have pos : g' < Level.depth y (hub₁).val := next.resident.1
  obtain ⟨U',H',fu,D',R',p',h',P',T',z',q',release⟩ := cal _ (Nat.zero_le _) ⟨_,pos⟩
  let _ := fu
  let c := R'.ofAxis hub₁
  have base : R'.hub c = hub₁ :=
    release.same (Fold.resident p₁ (Fold.wide place below.le))
  obtain ⟨u',pin'⟩ := Shift.unique release place below base
  rw [← base] at next
  obtain ⟨d',eq,ledger,short⟩ := Shift.deck y₀ release place below base pin' next
  have work : Scene y A' τ' f' pay' Y' g' T' z' q' c d' := by
    have pos' := Shift.room place below base
    exact ⟨release,release.member pos' (by rw [base];exact Fold.wide place below.le),
      pos',dye.binary,y₀.sound.own,y₀.sums,ledger⟩
  have match₀ := step.corr p₀ p₁ g₀ a₀ start stop.le atTime
  rw [← pin,← base] at match₀
  have live (i) (u : i ∈ region x (R.hub k,g)) : Aux.survives x w i := by
    rw [pin] at u
    exact ⟨_,(step.mark p₀ p₁ g₀ a₀ start stop.le).1,
      (step.mark p₀ p₁ g₀ a₀ start stop.le).2,u⟩
  have rel := relation r work match₀ (by rw [base,pin];exact step.pin)
    (fun _ h _ k => a₀.injective (live _ h) (live _ k)) (fun i h => shade i (live i h))
  rw [← eq] at same labels ⊢
  rw [← base]
  exact together r work rel l legs live old short pin' same labels plan sized ord

end NR15.Flag.Aux
