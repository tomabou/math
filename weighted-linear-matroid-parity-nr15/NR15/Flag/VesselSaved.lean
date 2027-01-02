import NR15.Flag.VesselRecord
import NR15.Flag.VesselPost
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

/-- The two memory words used in a single chronological stage. -/
abbrev Note (F : Type) := (Hearth.Demand F × Copper.Reply F) × Hearth.Bid F
def note (w : Cassette.History F) (n : ℕ) : Note F := (w.1 n,w.2 n)

theorem remembered (e : launch C δ x₀ u y) (lt : i < x₀.1.1) :
    note u.2 i = note (book x₀).2 i := by
  unfold launch at e
  split at e
  · obtain ⟨_,_,_,_,rfl⟩ := e
    simp [note,white,store,lt.ne,lt.ne']
  obtain ⟨_,_,_,_,_,rfl⟩ := e
  simp [note,black,store,lt.ne,lt.ne']

def stored (C : Relay.Solver F)
    (A : Matrix (Fin N) (Fin N) F) (r : Profile a x job f) (pay : Fin m → ℤ)
    (s : Fin N → ℤ) (V : Publication F N (Fin m)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (q₀ : Fold.Slot x) (d : Bool) (W₀ W₁ : Chamber.Cell F N m)
    (B Z₁ : TagTree.Array) (v : Note F) (D : Station.Stroke F N) (E : Pullback F N) :=
  let i := Sail.heading code r.sound t₀ pick q₀
  if d then
    let req := v.2.1.1.1
    PaleRecord r q₀ A pay s V W₀ W₁ v.2 ∧
    req.1.2.2.2.2 = B ∧ (Hearth.endWhite v.2).1.2.1 = Z₁ ∧
    req.2.1 = ξ ∧ req.1.2.1.2 = Wharf.pin i+1 ∧
    D.entry.1 = (Brine.entry v.2.1.1).1 ∧ D.side = ⊥
  else
    let job₀ := v.1.1.1.1
    let boat := job₀.1.1
    let H := boat.1.2.2
    Black r q₀ A pay s V C i B H W₀ W₁ v.1.2 E D ∧
    job₀.1.2.2.2.2 = B ∧ v.1.2.2.2.2.2 = Z₁ ∧
    job₀.2.1 = ξ ∧ boat = Sail.sailing a H i q₀ ∧
    job₀.1.2.1 = Torch.paper a q₀ (Torch.pairs a q₀) false ∧
    job₀.2.2 = W₀.shift ∧ W₁.shift = W₀.shift + Torch.swing job₀.1.2.1 ∧
    D.entry.1 = (Copper.entry (Hearth.order job₀,v.1.2)).1

/-- A saved step. The trial table may have changed after this step, so
we retain the old value existentially, while addresses, ledger entries
and the reply have fixed identities. -/
structure Saved (C : Relay.Solver F)
    (A : Matrix (Fin N) (Fin N) F) (r : Profile a x job f) (pay : Fin m → ℤ)
    (s : Fin N → ℤ) (V : Publication F N (Fin m)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F))
    (q₀ : Fold.Slot x) (d : Bool) (W₀ W₁ : Chamber.Cell F N m)
    (D : Station.Stroke F N) (B Z₁ : TagTree.Array) (v : Note F) : Prop where
  issued : stored C A r pay s V ξ code t₀ pick q₀ d W₀ W₁ B Z₁ v D E
  ready : Chamber.Live x V s W₀
  tip : W₀.pivot = Ramp.placeIn r.sound pick q₀ d
  place : W₀.level = Ramp.placeLevel q₀ d
  start : W₀.limit = Ramp.budgetAt r.sound q₀ code.1 t₀ (Ridge.start r.sound q₀+d.toNat) W₀.limit
  low : W₀.limit ≤ W₁.limit
  kept : TagTree.Agrees B Z₁ W₀.limit
  stroke : Pulse.Face.Safe x V job f (Chamber.face W₀) (Chamber.face W₁) D.entry.1
  result : ∃ L₀, Coffer r.sound code.1 t₀ s ξ E V Ψ q₀ d W₁ D Z₁ L₀

end NR15.Flag.Aux.Vessel



