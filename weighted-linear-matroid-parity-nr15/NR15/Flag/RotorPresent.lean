import NR15.Flag.RotorStable

/-! The same numerical stage certifies both directions when the
lower and upper memories are read at the packet's own addresses. -/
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

local notation "read₀" => (ite (back = true) G₁ G)
local notation "written₀" => (ite (back = true) G G₁)
local notation "active₀" => (Clipped.query (clip V a₁ j₀ (topPrice R p h k) dest₀ black))
variable (src : ∀ l : Cells d, black = false ∨ charcoal d l = true →
      (if back then G₁ else G) (addr l) = φ (E (Shadow.live d W l)))
    (out : ∀ i : Fin b.witness.seq.length, black = false ∨ Wires.palette V.2.1.1 i.val = true →
      (if back then G else G₁) (Bundle.name (Bundle.issued (Bundle.delivery V n
        (Prod.fst (h (R.hub k))))) i.val) = b.valueAt W E φ i)
    (still : ∀ i, ¬Script.marked (Issue.stage (Roster.board V,black,n)) i →
      (back = false → i ∉ Bundle.pool (Bundle.issued (Bundle.delivery V n
        (Prod.fst (h (R.hub k))))) black) → G i = G₁ i)


include b c src out still
theorem present (pin : ∀ i, j₀ ≠ addr i)
    (origin : read₀ j₀ = φ (E (axis F (R.hub k)))) :
    b.Present W E φ j₀ black a₁ dest₀ G G₁ act₀ mask₀ back := by
  have atSource (i : ℕ) (r : ¬act₀ i) : G i = read₀ i := by
    cases back
    · rfl
    exact still _ r (by simp)
  refine ⟨?_,?_,?_,b.stable c still,?_⟩
  · have t : ¬act₀ j₀ := by
      intro h
      obtain ⟨l,_,e,_⟩ := b.flagged h
      exact pin _ e.symm
    exact ⟨t,(atSource j₀ t).trans origin⟩
  · intro l h
    have u₀ := b.quiet c l h
    refine ⟨u₀,(atSource _ u₀).trans (src _ ?_)⟩
    cases black
    · exact Or.inl rfl
    exact Or.inr h.2
  · intro i r
    obtain ⟨l,w,rfl,e⟩ := b.flagged r
    have t := b.both src out w
    refine ⟨l,w.1,fun m => w.2.resolve_left (by simp [m]),e,?_⟩
    cases back
    · exact t
    exact t.symm
  intro f i h
  obtain ⟨v,g⟩ := b.fresh_at h
  refine ⟨?_,?_⟩
  · rw [v]; exact b.cable.beyond b.bill.valid c.limit (Nat.le_add_right _ _)
  subst back
  exact out _ g

include r covers base top in
theorem joint (pin : ∀ i, j₀ ≠ addr i)
    (origin : read₀ j₀ = φ (E (axis F (R.hub k)))) :
    Journal.Effect settings₀ L₀ mask₀ act₀ active₀ back G G₁ :=
  b.effect r c covers base top (b.store_names c).unique (b.present c src out still pin origin)

end Core.View
end NR15.Flag.Aux

