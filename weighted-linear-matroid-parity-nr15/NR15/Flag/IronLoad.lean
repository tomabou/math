import NR15.Flag.LaceLoad
/-! On a restricted pass only the requested colour must be
reserved outside the mutable range. Carryover is protected by the
old numerical cutoff and address injectivity. -/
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

variable {S : Set ℕ}


include b c
theorem away (a : Arrived q K₀ tag X μ A₀ b)
    (i : Cells d) (l : i ∉ heavyArms d u) : addr i ∉ after₀ := by
  intro m
  have y := (b.lawful (black:=black) (a₁:=fun _ => 0) (j₀:=0) c a).pass
  obtain ⟨j,v,_,t⟩ := mem_pool.mp (y.before _ (y.retain _ m (c.limit i)))
  let k : Fin (d u).n := ⟨j,v.trans_eq c.prior.len⟩
  have g : armCell d u k = i := c.inj ((named c k).symm.trans t)
  exact l (mem_image.mpr ⟨k,mem_univ _,g⟩)

include r covers base top
theorem colored_load (a : Arrived q K₀ tag X μ A₀ b)
    (e : D₀ O = trigger (task₀,costs₀,a₁,j₀) t)
    (low : ∀ i ∈ pool X black, i < n)
    (inclusion : after₀ ⊆ S)
    (pivot : j₀ ∉ S)
    (out : ∀ i, i ∉ heavyArms d u → black = false ∨ charcoal d i = true → addr i ∉ S)
    (pin : ∀ i, j₀ ≠ addr i)
    (given : fixedPieces d u addr j₀ black W Z₁ E φ G) :
    Lace.Works D₀ O L₀ back black X list₀
      (φ ∘ lookup X (E ∘ W ∘ armCell d u))
      (φ ∘ lookup list₀ ((E.comp (Shadow.back z)) ∘ Shadow.Screen.grow W Z₁ b.rev))
      after₀ S G := by
  refine ⟨⟨_, b.hopped (W:=W) (Z₁:=Z₁) (φ:=φ) (E:=E) r c covers base top a e low
    (fun h => pivot (inclusion h)) (b.away c a) pin,
    given,?_⟩,?_⟩
  · intro H K g f
    exact ⟨(g _ pivot).symm.trans f.1,fun i l p =>
      (g _ (out i l p)).symm.trans (f.2 i l p)⟩
  exact fun _ _ h => (h.2 h.1).elim

end Core.View
end NR15.Flag.Aux

