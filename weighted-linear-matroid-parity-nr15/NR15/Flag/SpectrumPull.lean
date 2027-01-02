import NR15.Flag.SpectrumProjection
import NR15.Flag.RotorPresent

/-! The scheduled increment for an ordinary arm uses only
non-ordinary addresses. In particular the old value need not
be present when preparing the correction. -/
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
  {y : Cabinet F} {g' : ℕ}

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


open Bundle NR15.Root.Flag
variable {J : Relay.Solver F}
    {addr : Cells d → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {tag : L → ℕ}
    {n : ℕ} {X : Packet} {V : Roster.Sheet F} {μ : Mem ℕ} {A₀ : TagTree.Array}
    (c : Core J d u addr K₀ tag n X V μ A₀)


open NR15.Flag.Numerical
namespace Core.View
variable [Nonempty (Wing d u)] (b : View d u addr n V)
    {W : Cells d → Fin N → F} {Z₁ : Fin N → F}
    (covers : Shadow.Screen.Ready d W)
    {a₁ : Mem F} (base : ∀ j, a₁ (addr j) = Shadow.Screen.read d W j)
    {i₀ : Wing d u}
    (idle : Wires.odd V.2.1 (addr (pole d u i₀)) = false)

variable {B : Type} [AddCommGroup B] [Module F B]
    {φ : Dual F B} {E : (Fin N → F) →ₗ[F] B}
    {G : Mem F} {L₀ : ℕ}
    (top : Nat.log 2 (Lane.count (settings z k u V a₁)+1) ≤ L₀)
    {pivot₀ : F} (pin : pivot₀ = φ (E Z₁))
local notation "basis₀" => (φ ∘ E ∘ W)
local notation "prior₀" => (basis₀ (pole d u i₀))
local notation "next₀" =>
  φ ((E.comp (Shadow.back z)) (Shadow.Screen.grow W Z₁ b.rev (b.position i₀)))
local notation "settings₀" => (settings z k u V a₁)


include b covers base idle in
theorem screen_pivot (t : settings₀.2.1 (wireKey d u i₀) ≠ 0) :
    Lane.rangeHit settings₀ (wireKey d u i₀) := by
  have h : settings₀.2.1 (wireKey d u i₀) = Shadow.Screen.correction W b.rev (b.position i₀) :=
    screen_value (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.dye b.tint b.price base idle
  have f := Shadow.Screen.interval covers _ (show Shadow.Screen.correction W b.rev (b.position i₀) ≠ 0 by rwa [← h])
  have m := cost_at (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.price i₀
  exact ⟨f.1.trans_eq m.symm,m.trans_le f.2⟩

include covers base idle top pin

theorem screen_increment
    (read : ∀ j ∈ scope d u addr V, G (addr j) = basis₀ j) :
    prior₀ + Lane.delta settings₀ L₀ 0 (wireKey d u i₀)
      (Wires.evaluate (Wires.plain V.2.1).1 G) pivot₀ = next₀ := by
  have a := b.cable.plain_separate b.bill.valid
    (M:=fun _ => prior₀) (y₀:=basis₀) idle rfl read
  have p := Lane.add_delta (z:=settings₀) (i:=wireKey d u i₀)
    (d:=Wires.evaluate (Wires.plain V.2.1).1 G) (t:=0) (v:=pivot₀)
    (fun _ => prior₀) b.live (b.screen_pivot covers base idle) top
  rw [p,Shadow.Screen.compute]
  have y : settings₀.2.1 (wireKey d u i₀) = Shadow.Screen.correction W b.rev (b.position i₀) :=
    screen_value (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.dye b.tint b.price
      base idle
  rw [y,pin]
  exact congrArg (fun t => t - _) a

theorem screen_black_increment
    (read : ∀ j ∈ scope d u addr V ∩ {i | charcoal d i = true}, G (addr j) = basis₀ j)
    (dark : charcoal d (pole d u i₀) = true) :
    prior₀ + Lane.delta settings₀ L₀ 0 (wireKey d u i₀)
      (Wires.evaluate (Wires.dense V.2.1).1 G) pivot₀ = next₀ := by
  have a := b.cable.dark_separate b.bill.valid
    (M:=fun _ => prior₀) (y₀:=basis₀) idle rfl read dark
  have p := Lane.add_delta (z:=settings₀) (i:=wireKey d u i₀)
    (d:=Wires.evaluate (Wires.dense V.2.1).1 G) (t:=0) (v:=pivot₀)
    (fun _ => prior₀) b.live (b.screen_pivot covers base idle) top
  rw [p,Shadow.Screen.compute]
  have y : settings₀.2.1 (wireKey d u i₀) = Shadow.Screen.correction W b.rev (b.position i₀) :=
    screen_value (r:=b.witness) b.bill.valid (all_arms d u) b.cable b.dye b.tint b.price
      base idle
  rw [y,pin]
  exact congrArg (fun t => t - _) a

end Core.View
end NR15.Flag.Aux


