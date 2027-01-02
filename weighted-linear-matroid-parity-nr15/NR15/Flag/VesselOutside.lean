import NR15.Flag.VesselTiny
import NR15.Flag.VesselDock
import NR15.Flag.SailReady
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

open NR53.Packing NR53.Branched.Rescan.Period
variable {alt : Alt A}
    {C₁ : Ledger F N (Fin m)}
    (walk : Tide x A job f pay s V alt E 0)
    (broad : Bound.Broad N x)
    (dye : Paint x s) (leaves : Identifies a Z m) (room : max N m ≤ n)
    (raw : ∀ c (i : Fin N), Beam.want s c i → Q c (Epoch.raw code i.val) (axis F i))

/-- Data made available by the previously processed chains.
Only the direct children require up-to-date physical rows. -/
structure OutsideData (p : Level.Sound N x) (q : Fold.Slot x)
    (V : Publication F N (Fin m)) (s : Fin N → ℤ)
    (E : Pullback F N) (Y : Fin N → Fin N → F) (Q : Mix.Reg F N)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ)
    (z₀ : Mem Card) (Z : TagTree.Array) (cut : ℕ) : Prop where
  raw : ∀ c (i : Fin N), Beam.want s c i → Q c (Epoch.raw code i.val) (axis F i)
  leaf : ∀ r, under p q r → ∀ i, i ∈ Fold.Children p r →
    ¬IndexStack.wide i (Level.cell x (Fold.bot r+1) i) →
    ∀ j ∈ Level.cell x (Fold.bot r+1) i, Y j = axis F j
  secure : ∀ u, under p q u → ∀ r, Fold.Child p u r → rank p r < rank p q →
    Crossing.support (z₀ r.val).1 false ⊆ keepers code.1 p t₀ r
  owned : ∀ u, under p q u → ∀ r, Fold.Child p u r → rank p r < rank p q → Zone.endAt code.1 (address code.1 p t₀ r) ≤ cut
  completed : ∀ u, under p q u → ∀ r, Fold.Child p u r → rank p r < rank p q →
    ∃ W, Landed x V s (Fold.top r) (Fold.hub p r) (z₀ r.val)
      Z (Zone.endAt code.1 (address code.1 p t₀ r)) (Bottom.limit p r) W ∧
      (∀ j : Fin W.data.n, ∀ c, c = false ∨ W.data.tint j = 1 →
        Q c (Bundle.name (z₀ r.val).1 j.val) (E (Fold.top r) (W.value j))) ∧
      (∀ j ∈ Fold.Body p r,
        E (Fold.top r) (W.physical j) = Y j)

variable {cut : ℕ} (remote : OutsideData p q V s E Y₀ Q code t₀ z₀ Z cut)
include remote

theorem OutsideData.available (u : under p q q₁) (h : Fold.Child p q₁ q₀) (e : rank p q₀ < rank p q) :
    Available x V s (Fold.top q₀) (Fold.hub p q₀) (z₀ q₀.val) Z
      (Zone.endAt code.1 (address code.1 p t₀ q₀)) (Bottom.limit p q₀) := by
  obtain ⟨W,v,_⟩ := remote.completed q₁ u q₀ h e
  exact ⟨_,v.card⟩

theorem OutsideData.supplied (u : under p q q₁) (h : Fold.Child p q₁ q₀) (e : rank p q₀ < rank p q) :
    ∀ c j, j ∈ Bundle.pool (z₀ q₀.val).1 c → ∃ w, Q c j w := by
  obtain ⟨W,v,arms,_⟩ := remote.completed q₁ u q₀ h e
  have w : Docked x V s (Fold.top q₀) (Fold.hub p q₀) (z₀ q₀.val) Z
      (Zone.endAt code.1 (address code.1 p t₀ q₀)) (Bottom.limit p q₀) W E
      (E (Fold.top q₀) ∘ W.physical) Q (Bundle.name (z₀ q₀.val).1) :=
    ⟨v,fun _ _ => rfl,arms⟩
  exact w.supplies

theorem OutsideData.dock (u : under p q q₀)
    (v : Fold.Child p q₀ q₁) (e : rank p q₁ < rank p q₀)
    (keep : TagTree.Agrees Z B cut) (low : cut ≤ n) :
    ∃ W, Docked x V s (Fold.top q₁) (Fold.hub p q₁) (z₀ q₁.val) B
      n (Bottom.limit p q₁) W E Y₀ Q (Bundle.name (z₀ q₁.val).1) := by
  have f := e.trans_eq u.2.1.symm
  obtain ⟨W,w,h,t⟩ := remote.completed q₀ u q₁ v f
  have l := remote.owned q₀ u q₁ v f
  exact ⟨W,w.grow (fun i a₁ => keep i (a₁.trans_le l)) (l.trans low),
    fun j m => t j (Fold.in_body.mpr m),h⟩

end NR15.Flag.Aux.Vessel
