import NR15.Flag.RotorNotes

/-! Cost of the clipped circuit and its order channels. No list of
all output positions is used in the one-colour traversal. -/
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

open NR15.Flag.Rotor
local notation "active₀" => (Clipped.query (clip V a₁ j₀ (topPrice R p h k) dest₀ black))
local notation "made₀" =>
  ((action₀,(settings₀,mask₀,fun _ _ => (0:F),fun _ => (0:F)),active₀) : Rotor.Frame F)


include b in
theorem equal_fee : Query.charge active₀ = Query.charge (Script.cmds action₀) := by
  cases black
  · rfl
  have a : (Numerical.Packet.intersect V.2.1).1 = (Roster.extra V.2.1 true).1 := by
    rw [Linked.extra_size b.bill.valid]
    have l := Numerical.Packet.intersect_list b.bill.valid.small
    refine l.2.trans (congrArg card ?_)
    ext i
    simp [Linked.sublist,Roster.relevant]
  change (↑(Wires.dense V.2.1).1.1:ℝ) + (Numerical.Packet.intersect V.2.1).1 + 1 =
    (↑(Wires.dense V.2.1).1.1:ℝ) + (Roster.extra V.2.1 true).1 + 1
  rw [a]

include b in
theorem settled {l l' : Wing d u} (u₀ : act₀ (addr (pole d u l)))
    (v₀ : act₀ (addr (pole d u l')))
    (earlier : Script.ahead action₀ (addr (pole d u l)) (addr (pole d u l')) ∨
      addr (pole d u l) = addr (pole d u l')) :
    ordinal d u l ≤ ordinal d u l' := by
  rcases earlier with r|r
  · exact ((wing_lt d u _ _).mpr ((b.cable.ahead b.bill.valid _ _ u₀ v₀).mp r)).le
  have v : l = l' := b.cable.same_input b.bill.valid r
  exact le_of_eq (congrArg _ v)

include b in
theorem ordered : Rotor.sequence made₀ := by
  intro m f a g
  change ∀ i < m, act₀ (f i) at a
  have c : ∀ i, ∃ l : Wing d u, i < m →
      addr (pole d u l) = f i ∧ mask₀ (f i) = wireKey d u l := by
    intro i
    by_cases t : i < m
    · obtain ⟨l,_,e,y⟩ := b.flagged (a i t)
      exact ⟨l,fun _ => ⟨e,y⟩⟩
    exact ⟨Classical.choice inferInstance,fun h => (t h).elim⟩
  choose l h using c
  refine b.arranged (f:=l) (fun i u => (h i u).2) ?_
  intro i j r t
  rcases lt_or_eq_of_le r with r|rfl
  · apply b.settled (black:=black)
    · rw [(h i (r.trans t)).1]; exact a i (r.trans t)
    · rw [(h j t).1]; exact a j t
    rw [(h i (r.trans t)).1,(h j t).1]
    exact g i j r t
  exact le_rfl

end Core.View
end NR15.Flag.Aux

