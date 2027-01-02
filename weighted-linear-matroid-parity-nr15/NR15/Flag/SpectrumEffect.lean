import NR15.Flag.SpectrumLabel
import NR15.Flag.RotorPresent

/-! Verify the numerical effect required by the lifetime journal.
The same instruction may be used in reverse, keeping every
exceptional output as a saved copy. -/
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


variable (showing : b.screen_Present W Z₁ E φ j₀ black a₁ o G G₁ live₀ keys₀ back)

include showing
theorem screen_pivot_read {m : Mem F} (v : ∀ i, ¬live₀ i → m i = G i) :
    m j₀ = φ (E Z₁) :=
  (v _ showing.pin.1).trans showing.pin.2

theorem screen_inputs_read {m : Mem F} (v : ∀ i, ¬live₀ i → m i = G i) :
    ∀ j ∈ inputs d u addr V black, m (addr j) = basis₀ j :=
  fun i h => (v _ (showing.scope i h).1).trans (showing.scope i h).2

include covers base top in
theorem screen_scale {m : Mem F} (v : ∀ i, ¬live₀ i → m i = G i)
    {i : ℕ} (u₀ : live₀ i) :
    G i + Journal.signed back (Journal.rateAt settings₀ L₀ (keys₀ i) query₀ m) = G₁ i := by
  obtain ⟨l,z,g,e,h,q⟩ := showing.ordinary i u₀
  rw [e]
  have p := b.screen_pivot_read showing v
  have w := b.screen_inputs_read showing v
  apply Journal.traversal _ _ h q
  cases black
  · exact b.screen_increment covers base z top p w
  exact b.screen_black_increment covers base z top p w (g rfl)

include r c covers base top inj in
theorem screen_effect :
    Journal.Effect settings₀ L₀ keys₀ live₀ query₀ back G G₁ := by
  refine Journal.verify (fun _ v _ u => b.screen_scale covers base top showing v u)
    showing.quiet ?_
  intro f m v j y
  have e := b.screen_fitted c base j₀ inj black
  let l : Fin b.witness.seq.length := ⟨j,mem_range.mp (e.len y)⟩
  obtain ⟨p₀,w⟩ := showing.emitted f l y
  have w₀ : payload.1.2.2.1 = j₀ := by cases black <;> rfl
  have w₁ : payload.1.2.2.2 = o := by cases black <;> rfl
  have u := e.read r.work (b.screen_inputs_read showing v)
    ((congrArg m w₀).trans (b.screen_pivot_read showing v)) l y
  rw [w₁] at u
  change ¬live₀ (payload.1.2.2.2 j) ∧ Query.run query₀ m (payload.1.2.2.2 j) = G₁ (payload.1.2.2.2 j)
  rw [w₁]
  exact ⟨p₀,u.trans w.symm⟩

end Core.View
end NR15.Flag.Aux


