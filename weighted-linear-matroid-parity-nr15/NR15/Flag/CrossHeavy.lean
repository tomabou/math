import NR15.Flag.CrossActive
import NR15.Flag.SpectrumPresent
import NR15.Flag.PulseHeavy
/-! Logical contraction of a heavy stage, preserving the old
closed arms on the reverse traversal. -/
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

    {j₀ : ℕ} {o : Mem ℕ} (inj : Set.InjOn o (range (Wires.len V.2.1.1)))
    {black back : Bool} {live₀ : ℕ → Prop} {keys₀ : Mem ℕ} {G₁ : Mem F}
local notation "basis₀" => (φ ∘ E ∘ W)
local notation "settings₀" => (settings z k u V a₁)
local notation "payload" => (clip V a₁ j₀ (topPrice R p h k) o black)
local notation "query₀" => (Clipped.query payload)

local notation "task₀" => (Bundle.delivery V n (Prod.fst (h (R.hub k))))
local notation "list₀" => (Bundle.issued task₀)
local notation "action₀" => (Issue.stage (Roster.board V,black,n))
local notation "act₀" => (Script.marked action₀)
local notation "mask₀" => (Issue.keyOf (Roster.board V,black,n))
local notation "dest₀" => (Bundle.name list₀)


open Crossing
variable {O : ℕ} {D₀ : Mem (Pulse.Event F)} {t : ℤ}
    {src dst : Mem F} {Req : Crossing.Claim F}
local notation "before₀" => (Crossing.support X black)
local notation "after₀" => (Crossing.support list₀ black)
local notation "head₀" => (R.hub k)
local notation "pre₀" => (z.hubs.hub (Subtype.val u))
local notation "costs₀" => (Drain.before R p h head₀,Drain.before R p h pre₀,topPrice R p h k)
include b c r covers base top
theorem crosses (a : Arrived q K₀ tag X μ A₀ b)
    (e : D₀ O = trigger (task₀,costs₀,a₁,j₀) t)
    (low : ∀ i ∈ pool X black, i < n)
    (stable₀ : ∀ G H, hold after₀ G H → Req G → Req H)
    (pin : ∀ i, j₀ ≠ addr i)
    (in₀ : ∀ G, sees before₀ src G → Req G →
      G j₀ = φ (E Z₁) ∧ ∀ l : Cells d, black = false ∨ charcoal d l = true →
        G (addr l) = φ (E (W l)))
    (out₀ : ∀ H, sees after₀ dst H →
      ∀ i : Fin b.witness.seq.length, black = false ∨ Wires.palette V.2.1.1 i.val = true →
        H (dest₀ i.val) = b.screen_valueAt W Z₁ E φ i) :
    Pass D₀ O 1 black L₀ back after₀
      (fun G => sees before₀ src G ∧ Req G)
      (stores before₀ after₀ src dst Req) := by
  have y := congrArg (fun v => Pulse.reel v black) e
  rw [trigger_at] at y
  refine Crossing.active low ?_ stable₀ ?_
  · rw [y]
    exact (b.lawful (black:=black) (a₁:=a₁) (j₀:=j₀) c a).pass
  intro G H g h₀ p₀ m
  rw [y] at m ⊢
  obtain ⟨p,w⟩ := in₀ _ g p₀
  have f := out₀ _ h₀
  cases back
  · exact b.screen_joint (back:=false) (black:=black) (G:=G) (G₁:=H) r c
      covers base top w f m pin p
  exact b.screen_joint (back:=true) (black:=black) (G:=H) (G₁:=G) r c
      covers base top w f (fun i h l => (m i h l).symm) pin p

end Core.View
end NR15.Flag.Aux

