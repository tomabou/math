import NR15.Flag.VesselHere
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

variable {r₁' : Card}
    {W₂ : Chamber.Cell F N m}
    {a₀ b₀ : Fin N}
    {i₀ : Mem ℕ}

/-- Only the values inside the designated cell matter when the whole
matrix is reassembled from locally certified submatrices. -/
structure Near (x : Cabinet F) (E : Pullback F N)
    (a b : Chamber.Cell F N m) : Prop where
  same : Chamber.face a = Chamber.face b
  equal : EqualIn ((Chamber.node x E a).fund b.limit) (Chamber.node x E b)

def install (g : ℕ) (i : Fin N) (W : Chamber.Cell F N m)
    (Y : Fin N → Fin N → F) (v : Bundle.Packet) (t : ℤ) (k : ℕ) : Chamber.Cell F N m :=
  ⟨g,i,Y,W.data,W.value,v,t,k⟩

theorem replace_rows (e : ∀ i ∈ Level.cell x n a₀, W₀.physical i = Y₀ i) :
    Near x E (install n a₀ W₀ W₀.physical r₁ Δ k) (install n a₀ W₀ Y₀ r₁ Δ k) :=
  ⟨rfl,rfl,⟨Set.Subset.rfl,fun _ h => ⟨rfl,congrArg (E n) (e _ h)⟩⟩,rfl,rfl,rfl⟩

theorem keep_rows (lev : W₀.level = n) (pin : W₀.pivot = a₀) (pkt : W₀.packet = r₁)
    (e : ∀ i ∈ Level.cell x n a₀, W₀.physical i = Y₀ i) :
    Near x E W₀ (install n a₀ W₀ Y₀ r₁ W₀.shift k) := by
  subst n a₀ r₁
  exact ⟨rfl,rfl,⟨Set.Subset.rfl,fun _ h => ⟨rfl,congrArg (E W₀.level) (e _ h)⟩⟩,rfl,rfl,rfl⟩

variable {uid : Fin N → ℕ} {T₁ : Station.Node F N}
    (v₁ : Near x E W₀ W₁)

include v₁
theorem Near.here :
    Chamber.content x E s uid W₁ ≤ Chamber.content x E s uid W₀ := by
  let A := (Chamber.node x E W₀).fund W₁.limit
  let B := Chamber.node x E W₁
  have h : EqualIn A B := v₁.equal
  change Station.direct s uid B.chart B ≤ Station.direct s uid A.chart A
  rw [← h.direct_eq]
  apply sup_le_sup _ le_rfl
  rintro c i v ⟨j,a,m,y,rfl⟩
  rw [← h.dom] at a
  exact ⟨j,a,m,y,(h.rel.2 j a).2⟩

theorem Near.boundary (g : Beat p q q₀ false n)
    (e : T₁ = Ramp.refill p q K t₀ n E W₀)
    (low : W₁.limit = Zone.openAt K (address K p t₀ q₀)) :
    EqualIn T₁ (Chamber.node x E W₁) := by
  rw [e,Ramp.refill,Ramp.at_heavy g,← low]
  exact v₁.equal

end NR15.Flag.Aux.Vessel
