import NR15.Flag.RotorKeys
import NR15.Flag.RotorEffect

/-! Active names are exactly tracked ordinary wires. Inputs to
the clipped circuit are outside that set, in both colour modes. -/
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
    {W : ∀ i, Fin (d i).n → Fin N → F}
    (covers : ∀ i, Shadow.Shows z.hubs (Drain.before R p h) s i.val (d i) (W i))
    {a₁ : Mem F} (base : ∀ j, a₁ (addr j) = Shadow.source d W j)
    {i₀ : Wing d u}
    (idle : Wires.odd V.2.1 (addr (pole d u i₀)) = false)

variable {B : Type} [AddCommGroup B] [Module F B]
    {φ : Dual F B} {E : (Fin N → F) →ₗ[F] B}
    {G : Mem F} {L₀ : ℕ}
    (top : Nat.log 2 (Lane.count (settings z k u V a₁)+1) ≤ L₀)

    {j₀ : ℕ} {o : Mem ℕ} (inj : Set.InjOn o (range (Wires.len V.2.1.1)))
    {black back : Bool} {live₀ : ℕ → Prop} {keys₀ : Mem ℕ} {G₁ : Mem F}
local notation "basis₀" => (φ ∘ E ∘ Shadow.live d W)
local notation "settings₀" => (settings z k u V a₁)
local notation "payload" => (clip V a₁ j₀ (topPrice R p h k) o black)
local notation "query₀" => (Clipped.query payload)

local notation "task₀" => (Bundle.delivery V n (Prod.fst (h (R.hub k))))
local notation "list₀" => (Bundle.issued task₀)
local notation "action₀" => (Issue.stage (Roster.board V,black,n))
local notation "act₀" => (Script.marked action₀)
local notation "mask₀" => (Issue.keyOf (Roster.board V,black,n))
local notation "dest₀" => (Bundle.name list₀)


include b in
theorem flagged {i : ℕ} (w : act₀ i) :
    ∃ l : Wing d u, Linked.wants (charcoal d) addr V.2.1 black (pole d u l) ∧
      addr (pole d u l) = i ∧ mask₀ i = wireKey d u l := by
  obtain ⟨l,b₀,rfl⟩ := (b.cable.active_iff b.bill.valid).mp w
  exact ⟨l,b₀,rfl,b.cable.key_of b.bill.valid b₀⟩

include b c in
theorem quiet (l : Cells d) (a : l ∈ inputs d u addr V black) :
    ¬act₀ (addr l) := by
  intro p
  obtain ⟨v,m,w,_⟩ := b.flagged p
  have e := c.inj w
  have t : l ∈ scope d u addr V := by
    unfold inputs at a
    split at a
    · exact a.1
    exact a
  rw [← e] at t
  rcases t with t | t
  · exact t (all_arms d u _)
  exact Bool.false_ne_true (m.1.symm.trans t)

include b in
theorem retained (a : Wires.odd V.2.1 (addr (pole d u i₀)) = false) :
    dest₀ (b.position i₀).val = addr (pole d u i₀) :=
  b.cable.reserved b.bill.valid a

include b c in
theorem store_names : Bundle.Stores b.result list₀ := by
  apply NR15.Flag.Ordered.TF.stored (r:=b.witness) (g:=b.bill.valid)
    (set:=all_arms d u) (l:=b.cable) (tone_binary:=b.dye) (tint:=b.tint) (price:=b.price)
  · exact c.limit
  exact exposed_arms d u

include b in
theorem fresh_at {i : ℕ} (a : i ∈ Numerical.Choice.keys payload.1.1.2) :
    dest₀ i = n+i ∧ Bundle.wanted list₀ black i := by
  rw [b.keys j₀ black] at a
  cases black
  · exact ⟨b.cable.issued b.bill.valid a,Or.inl rfl⟩
  obtain ⟨w,q⟩ := mem_filter.mp a
  exact ⟨b.cable.issued b.bill.valid w,Or.inr q⟩

end Core.View
end NR15.Flag.Aux

