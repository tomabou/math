import NR15.Flag.RotorAddress

/-! A slot that is neither written nor marked is unchanged. Every
active copy has its old name and reads the same heavy position. -/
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


include b c in
theorem outside {i : ℕ} (f : i ∈ Bundle.pool list₀ black) (a : ¬act₀ i) :
    Journal.residual active₀ i := by
  obtain ⟨j,v,g,rfl⟩ := Bundle.mem_pool.mp f
  let p₀ : Fin b.witness.seq.length := ⟨j,v.trans_eq b.bill.valid.correct.size⟩
  have t : j ∈ Wires.residual addr (heavyArms d u) V.2.1 := by
    by_contra q
    obtain ⟨l,m,h⟩ := b.cable.leaves b.bill.valid (exposed_arms d u) p₀ q
    have r : (b.position l).val = j := congrArg Fin.val h
    rw [← r,b.retained m] at a
    apply a
    apply (b.cable.active_iff b.bill.valid).mpr
    refine ⟨l,⟨m,?_⟩,rfl⟩
    change black = false ∨ Wires.palette V.2.1.1 j = true at g
    rw [← r] at g
    change black = false ∨ Wires.palette V.2.1.1 (locus b.bill.valid (all_arms d u) l).val = true at g
    rw [b.cable.point b.bill.valid,b.cable.color_tip b.bill.valid] at g
    exact g
  refine ⟨j,?_,?_⟩
  · change j ∈ Numerical.Choice.keys (clip V a₁ j₀ (topPrice R p h k) dest₀ black).1.1.2
    rw [b.keys j₀ black]
    split
    next e => exact mem_filter.mpr ⟨t,g.resolve_left (by simp [e])⟩
    exact t
  cases black <;> rfl

include b c still in
theorem stable : Journal.unchanged active₀ act₀ back G G₁ :=
  fun i h q => still i h fun e m => q e (b.outside c m h)

include src out
theorem both {l : Wing d u} (h₀ : Linked.wants (charcoal d) addr V.2.1 black
    (pole d u l)) :
    read₀ (addr (pole d u l)) = basis₀ (pole d u l) ∧
    written₀ (addr (pole d u l)) = b.valueAt W E φ (b.position l) := by
  refine ⟨src _ h₀.2,?_⟩
  rw [← b.retained h₀.1]
  apply out
  unfold position
  rw [b.cable.point b.bill.valid,b.cable.color_tip b.bill.valid]
  exact h₀.2

end Core.View
end NR15.Flag.Aux

