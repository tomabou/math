import NR15.Shoal.Ceiling
import NR15.Shoal.Make
import NR15.Sail.Walk
import NR15.Sail.Cap
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Regrade

open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Repair NR53.Repair.Actual
open NR53.Repair.Actual.Forest NR53.Repair.Actual.Middle NR53.Branched
open NR53.Branched.Rescan.Renew
open NR53.Wedge NR53.Wedge.Spin NR53.Phase NR53.Substitute.Pool
open NR15.Slope NR15.Meter NR15.Descent Finset
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n r p h d o k j₀ t b H N R W : ℕ}
  {A : Mat F r p} {c w : Fin p → ℤ} {J : Selection p} {S : Selection r} {L : Prices r h}
  {τ ν : Reprice.Task (Ordinary.Name p S) n} {a : Layout p S n}
  {v : Addr} {l : Ordinary.Answer} {z : Cabinet F} {x : Tableau F}
  {old newer m : Mem Bool} {labels : Mem ℕ} {y : Panel F} {u : Bank.Old F n}
  {K C D G : Matrix (Fin n) (Fin n) F} {M B : (Fin n → F) →ₗ[F] (Fin n → F)}
  {i j : Fin n} {P : Mouth.Scale} {s : Raise.Batch F} {X : Meter.Source F n}
variable [NeZero n]
variable {out : Raise.Done F} {z' : Cabinet F} {u' : Bank.Old F n}
  {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {ν₀ : Reprice.Task (Ordinary.Name p S) n}
  {V : Grid F}
open NR53.Phys.Uncut NR53.Phys.Uncut.Timeline.Track
variable {solver : Sparse.Input F → Sparse.Stage F}
open NR15.Shoal
variable {T cap e f : ℕ} {b₁ b₀ : Bank.New F n}
  {book : Mem Chain.Strip} {Z₀ Z₁ : Chain.Desk F} {δ μ : ℝ}

/-- The same physical old deck and chart are used by the contact certificate and the descent. -/
structure Frame (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (l : Ordinary.Answer)
    (v : Addr) (d : ℕ) (old newer : Mem Bool) (labels : Mem ℕ)
    (z : Cabinet F) (x : Tableau F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F)) : Prop where
  ready : ∃ T cap, Challenge τ A c L (chosen p newer) l v d old newer labels T cap z x K M
  exterior : Exterior (currentPin n z) (evalAt n z.1.1.1.2) K
  traced : Bridge.History τ A L c (chosen p old) (chosen p newer) (evalAt n z.1.1.1.2)
    M (readable n x)
  plain : Thick (Ridge.deck n z)

structure Bound (P : Mouth.Scale) (n d W H : ℕ) : Prop where
  small : Sizes P W H
  label : P.2.1 = d
  pair : Strand.Enough P
  floor : 8 ≤ P.2.2

structure Trip (τ : Reprice.Task (Ordinary.Name p S) n)
    (A : Mat F r p) (c : Fin p → ℤ) (L : Prices r h) (l : Ordinary.Answer)
    (v : Addr) (d : ℕ) (old newer : Mem Bool) (labels : Mem ℕ)
    (z : Cabinet F) (x : Tableau F) (K : Matrix (Fin n) (Fin n) F)
    (M : (Fin n → F) →ₗ[F] (Fin n → F))
    (P : Mouth.Scale) (R W H : ℕ) (m : Mem Bool)
    (solver : Sparse.Input F → Sparse.Stage F) (y : Panel F) (u : Bank.Old F n)
    (book : Mem Chain.Strip) (k t : ℕ) (B : (Fin n → F) →ₗ[F] (Fin n → F))
    (ν : Reprice.Task (Ordinary.Name p S) n) (G D : Matrix (Fin n) (Fin n) F) : Prop where
  job : Frame τ A c L l v d old newer labels z x K M
  size : Bound P n d W H
  shown : Valid (source τ z x old newer P R) m y u
  map : Route (source τ z x old newer P R) book 0
    (Descent.initial (source τ z x old newer P R) K) u k t
  script : openRun (openJob (source τ z x old newer P R) m) (y,k,book)
    (expense (source τ z x old newer P R))
  floor : Material τ A c L (chosen p newer) l (Shoal.floor d y) x
    (batch n d p H v old newer (Shoal.floor d y) x)
    labels solver (source τ z x old newer P R) W u B ν G D


end NR15.Regrade
