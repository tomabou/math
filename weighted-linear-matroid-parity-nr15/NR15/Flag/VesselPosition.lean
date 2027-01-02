import NR15.Flag.VesselFuture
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

def live (H : Mem Card) (B : TagTree.Array) (G : Grid F)
    (W₀ : Chamber.Cell F N m) : Status F :=
  (H,B,G,W₀.shift,W₀.limit,W₀.packet)

def inventory (u : Note F) : Mem Card := u.1.1.1.1.1.1.1.2.2

/-- End-point invariants for a partial run. `cut` bounds a previously
occupied portion of the tag array. The already processed prefix may
contain transported entries below that threshold. -/
structure Position (C : Relay.Solver F)
    (A : Matrix (Fin N) (Fin N) F) (r : Profile a x job f) (pay : Fin m → ℤ)
    (s : Fin N → ℤ) (V : Publication F N (Fin m)) (ξ : Mem ℕ)
    (code : Epoch.Codes) (t₀ : Fold.Slot x → ℕ) (pick : Fold.Slot x → Fin N)
    (E : Pullback F N) (Ψ : ℕ → Dual F (Fin N → F))
    (q : Fold.Slot x) (B' : Mem (Mix.Reg F N))
    (cut : ℕ) (z₀ : Mem Card) (Z : TagTree.Array) (L₂ : Grid F) (seed : Chamber.Cell F N m)
    (J l n : ℕ) (T₀ : Mem (Station.Node F N)) (D₀ : Mem (Station.Stroke F N))
    (X : Mem (Chamber.Cell F N m)) (H : Mem Card) (B : TagTree.Array) (L₀ : Grid F)
    (w : Cassette.Record F) : Prop where
  index : T₀ n = Ramp.refill r.sound q code.1 t₀ n E (X n)
  past : ∀ i ≤ n, T₀ i = Ramp.refill r.sound q code.1 t₀ i E (X i)
  course : Ramp.Recorded r.sound q code.1 J l n s ξ B' T₀ D₀ w
  log : Journal C A r pay s V ξ code t₀ pick E Ψ q n D₀ X B w.2
  remote : ∀ u, rank r.sound u < rank r.sound q → H u.val = z₀ u.val
  ledgers : ∀ i < n, ∀ e, Beat r.sound q e false i →
    ∀ h, rank r.sound h < rank r.sound q → inventory (note w.2 i) h.val = z₀ h.val
  former : TagTree.Agrees Z B cut
  trial : Future r.sound q n Ψ B' L₀
  seed : X 0 = seed
  initial : n=0 → H=z₀ ∧ B=Z ∧ L₀=L₂
  latest : 0<n → ∀ q₀ d, Beat r.sound q q₀ d (n-1) →
    Coffer r.sound code.1 t₀ s ξ E V Ψ q₀ d (X n) (D₀ (n-1)) B L₀ ∧
      H q₀.val = Chamber.card ((a,q₀.val),(X n).packet)

def Ahead (p : Level.Sound N x) (q : Fold.Slot x)
    (K : ℕ) (t : Fold.Slot x → ℕ) (cut n : ℕ) :=
  ∀ i, n ≤ i → ∀ r d, Beat p q r d i → cut ≤ address K p t r

variable (v : Position C A r₁' pay s V ξ code t₀ pick E Ψ q B'
      cut z₀ Z L₂ seed J l n T₀ D₀ X₀ H B L₀ w₀)
    (ahead : Ahead p q code.1 t₀ cut n)
    (piece : Printed C A r₁' pay s V ξ code t₀ pick E Ψ q₀ d W₀ W₁ D B n J l (D₀ (n-1)) (B' n) u)

variable (small : (X₀ n).limit ≤ W₀.limit)
include g ahead piece v small
theorem stamp_low : cut ≤ W₀.limit := by
  have h : cut ≤ Zone.openAt code.1 (address code.1 p t₀ q₀) :=
    (ahead _ le_rfl _ _ g).trans (by unfold Zone.openAt Zone.start Zone.mark; omega)
  cases d
  · have eq := piece.written.start
    rw [Bool.toNat_false,Nat.add_zero,Ramp.at_heavy (one (.self _ _))] at eq
    exact h.trans_eq eq.symm
  have e : n = Ridge.start p q₀ + 1 := g.time
  have j : Beat p q q₀ false (n-1) := by
    rw [e,Nat.add_sub_cancel]
    exact one g.sub
  exact (h.trans (v.latest (by omega) _ _ j).1.lower).trans small

end NR15.Flag.Aux.Vessel

