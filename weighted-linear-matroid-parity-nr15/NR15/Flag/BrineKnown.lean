import NR15.Flag.BrineJob
import NR15.Flag.BrineRead
import NR15.Flag.BrinePair
/-! Discharging the actual input hypotheses of the white
merging procedure with a single mixed subrectangle. -/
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



variable (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)

open Aux Bundle
variable {B₀ : Wedge.Form F (Fin N → F)} {E₀ : Pullback F N}
    {W : Fin N → Fin N → F} {C : Fin d₀.n → Fin N → F}
    {D₀ : Brine.Request F} {P₀ Q₁ : Mix.Reg F N}
    (ticket : D₀.1.1 = (Slip.clear M,a.val,I))
    (plan : Layout r.sound a I)
    (pass : Pale.Walk x A τ f pay s y B₀ E₀)
    (v : Under x (Fold.bot a) (Fold.hub r.sound a) s d₀ C)
    (ws : Physical x s (Fold.bot a) (Fold.hub r.sound a) W)
    (sheet : Mix.Covers B₀.val P₀ Q₁ D₀.2.2.1)
    (read : ∀ i ∈ Fold.Body r.sound a \ Fold.Core r.sound a,
      P₀ false (D₀.2.1 i.val) (E₀ (Fold.gate r.sound a i) (axis F i)))
    (src₀ : Stores d₀ D₀.1.2.1.1)
    (columns : ∀ i, d₀.tint i = 1 → Q₁ true (Bundle.name D₀.1.2.1.1 i.val) (E₀ (Fold.bot a) (C i)))
    (tip : s (Fold.hub r.sound a) = 1 → Q₁ true (D₀.2.1 (Fold.hub r.sound a).val)
      (E₀ (Fold.bot a) (W (Fold.hub r.sound a))))
    (prices : ∀ i : Fin d₀.n, D₀.2.2.2 (Bundle.name D₀.1.2.1.1 i.val) =
      probe x (Fold.top a) (Fold.bot a) (Fold.hub r.sound a) (C i))
local notation "top₀" => (Fold.top a)
local notation "bot₀" => (Fold.bot a)
local notation "hub₀" => (Fold.hub (Profile.sound r) a)
local notation "adjust₀" => (Flood.oldArm (Profile.sound r) a W d₀ C)
local notation "base₀" => (Brine.input D₀)

include r ticket

theorem input_hub : Slip.head D₀.1.1 = Fin.val hub₀ := by
  rw [ticket,Slip.head]
  change Fold.headAt (Fold.Panel.directory M).1 a.val = _
  rw [r.valid.dir]
  rfl

theorem input_cap : base₀.1.2 = cap x top₀ bot₀ hub₀ := by
  have h : Slip.firstDepth D₀.1.1 = top₀ ∧ Slip.lastDepth D₀.1.1 = bot₀ := by
    rw [ticket,Slip.firstDepth,Slip.lastDepth]
    change Fold.firstAt (Fold.Panel.directory M).1 a.val = _ ∧
      Fold.lastAt (Fold.Panel.directory M).1 a.val = _
    rw [r.valid.dir]
    exact ⟨rfl,rfl⟩
  have p : Slip.wage D₀.1.1 = Slice.wage x := by
    funext i j
    rw [ticket,Slip.wage]
    change Slice.wage (Fold.Panel.cabinet M) i j = _
    rw [r.same,Fold.thin_wage]
  change Brine.ceiling D₀.1.1 = _
  rw [Brine.ceiling,Brine.upper,Slip.low,input_hub r ticket,p,h.1,h.2,cap,two_mul]
  rfl

theorem input_pass :
    Brine.pass D₀ = ((Fold.fringe (Fold.Panel.lists M a.val),D₀.2.1,D₀.2.1 (Fin.val hub₀)),
      base₀,D₀.2.2.1) := by
  rw [Brine.pass,input_hub r ticket,ticket]
  rfl

include src₀ prices in
theorem white_trial (i : Fin d₀.n) :
    Brine.trial D₀ i.val = debit x top₀ bot₀ hub₀ (d₀.price i) (C i) :=
  Flood.coefficient_lookup (trial:=base₀) src₀ (input_cap r ticket) prices i

include plan calendar grows pass sheet read src₀ columns tip prices ws v
theorem input_knows :
    Slip.Knows B₀ E₀ d₀ (E₀ top₀ ∘ adjust₀) (Brine.job D₀) := by
  intro t h l g k e
  obtain ⟨i,w,rfl,z⟩ := Slip.arrives r calendar grows plan ticket h e
  change Brine.table (Brine.pass D₀) i.val (Bundle.name D₀.1.2.1.1 l.val) =
    B₀.val _ (E₀ (Slip.step D₀.1.1 t) (Batch.axisAt F N i.val))
  rw [input_pass r ticket,z,Batch.axis]
  exact Flood.reads_dark (trial:=base₀) r.sound.own r.sums ws v pass sheet
    (r.more a).fringe read src₀ columns tip (input_cap r ticket) prices l g w

end Pale
end NR15.Flag.Ordered
