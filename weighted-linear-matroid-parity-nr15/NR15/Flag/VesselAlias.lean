import NR15.Flag.VesselBow
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Vessel
open NR53 NR53.Phys NR53.Phys.Bands NR53.Front NR15.Run
open NR15.Tier Finset Module NR15.Flag.Numerical NR15.Flag.Ordered
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F]
    {N K J m n t i j k l h r o L S R : ℕ}
    {x : Cabinet F} {p : Level.Sound N x}
    {q q₀ q₁ : Fold.Slot x}
    {s : Fin N → ℤ} {ξ : Mem ℕ} {E : Pullback F N}
    {d : Bool} {ι : Type} {T : ι → ℝ}
    {δ : ℝ} {C : Relay.Solver F}
open Station.Menu

variable {x₀ : Task F} {v₀ : State F} {u : Gift F}
    {y z : ℝ}

variable {a : Fold.Panel F} {z₀ : Mem Card} {σ τ : Mem ℕ}
    {t₀ : Fold.Slot x → ℕ} {pick : Fold.Slot x → Fin N}
    {code : Epoch.Codes} {P Q : Mix.Reg F N}
    {Y₀ : Fin N → Fin N → F} {b : ℕ} {G L₀ : Grid F}
    {st : Status F} {w₀ : Cassette.Record F}
    {B : TagTree.Array} {H : Mem Card}
    {Δ : ℤ} {j₀ : ℕ} {r₁ : Bundle.Packet}
open NR53.Phys.Drain NR53.Skew NR53.Wedge.Recover
variable {U : Type} {job : Reprice.Task U N} {f : Fin m → U} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} {V : Publication F N (Fin m)}
    {Z : TagTree.Array} {W : Fold.Slot x → ℕ}
    (r₀ : Profile a x job f)
    (stamp : ∀ q : Fold.Slot x, σ q.val = t₀ q)
    (focus : ∀ q : Fold.Slot x, τ q.val = (pick q).val)
    (g : Ridge.Beat p q q₀ d n)
open Ordered.Pale

variable {D : Station.Stroke F N} {W₀ W₁ : Chamber.Cell F N m}
    {Ψ : ℕ → Dual F (Fin N → F)} {page : Page F}
open Ridge NR53.Skew.Hubs NR53.Wedge

variable {w : Cassette.History F} {Z₁ : TagTree.Array}
    {T₀ : ℕ → Station.Node F N} {D₀ : ℕ → Station.Stroke F N}
    {Y : Station.Node F N}

variable {X₀ : Mem (Chamber.Cell F N m)}
    {r₁' : Profile a x job f}
    {w₁ : Cassette.History F}
    {tag : TagTree.Array}

variable {B' : Mem (Mix.Reg F N)} {shelf : Ramp.Rack.ListAt}

variable {cut : ℕ} {seed : Chamber.Cell F N m}
    {L₂ : Grid F}


open Bottom
variable {b₁ : Wharf.Form F} {D₁ : Ledger F N (Fin m)}
    (prior₀ : Bundle.Stores D₁ (Bottom.prior b₁.1 (Wharf.center b₁.2)))
    (none₀ : Wharf.last b₁.2 = 0)
    (row₁ : Wharf.target b₁ = Wharf.packet b₁ (Wharf.center b₁.2))
local notation "tar₀" => (Wharf.target b₁)
local notation "pre₀" => (Wharf.packet b₁ (Wharf.center (Prod.snd b₁)))

include row₁ none₀
theorem alias_at (i) (h : i < Bundle.count tar₀) :
    Bundle.name tar₀ i = Wharf.copy b₁.2 i := by
  rw [row₁] at h ⊢
  change tab 0 (Bundle.count pre₀) (Wharf.arm b₁ (Wharf.center b₁.2)) i = _
  rw [tab_in _ _ h,Wharf.arm,ite_eq_left ⟨rfl,none₀⟩]

include prior₀ in
theorem alias_store : Bundle.Stores D₁ tar₀ := by
  refine ⟨by rw [row₁];exact prior₀.len,?_,by rw [row₁];exact prior₀.color,
    by rw [row₁];exact prior₀.price⟩
  intro i pi j pj h
  rw [alias_at none₀ row₁ i (mem_range.mp pi),alias_at none₀ row₁ j (mem_range.mp pj)] at h
  exact Nat.add_left_cancel h

end NR15.Flag.Aux.Vessel
