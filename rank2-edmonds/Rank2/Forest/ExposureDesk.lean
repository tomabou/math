import Rank2.Forest.ExposureAdvance
import Rank2.Internal.Gate
import Rank2.Internal.Short
import Rank2.Internal.Sizing

/-! Runtime input and random access to the pending
rank-two updates, charged entry by entry. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}

abbrev Desk (d m k : ℕ) := Both (Point d) (Both (Point m) (Ledger m k))

def entry (z : Fin d → K) (u : Fin m → K) (D : Book m k K) : Desk d m k K :=
  (z,u,D.pack)

def incumbent (d m k : ℕ) : Code (Desk d m k) (Point m) := .seq .snd .fst
def ledger (d m k : ℕ) : Code (Desk d m k) (Ledger m k) := .seq .snd .snd

structure Data (g : Gauge K) (h : ℕ) (z : Fin d → K) (u : Fin m → K) (D : Book m k K) :
    Prop where
  positive : 2 ≤ h
  symbols : Stage.Alphabet g h z
  bounded : Stage.Bounded g h u
  low : Low g h (Ledger m k) D.pack

namespace Data
variable (e : Data g h z u D)
include e

omit [DecidableEq K] in
theorem all : Low g h (Desk d m k) (entry z u D) :=
  ⟨e.symbols.2,e.bounded,e.low⟩

theorem fst : Cost g (.fst : Code (Desk d m k) (Point d)) (entry z u D) z 0 h :=
  Cost.fst e.all.1 _

theorem middle : Cost g (incumbent d m k) (entry z u D) u 0 h :=
  (Cost.snd _ e.all.2).left

theorem last : Cost g (ledger d m k) (entry z u D) D.pack 0 h :=
  (Cost.snd _ e.all.2).right

theorem reads : ReadsAt g (Book.read (ledger d m k)) (entry z u D) D.flat
    (Book.readW k) (Book.readH k h) :=
  Book.read_ok e.last

end Data

def subF (d k : ℕ) (σ : Fin 6 → Fin m) : Code (Desk d m k) (Internal.Face 6) :=
  .matrix fun i j => Book.read (ledger d m k) (.addr (Play.lift σ i)) (.addr (Play.lift σ j))

def subW (k : ℕ) := Code.matCost 13 13 (Book.readW k)
def subH (k h : ℕ) := Book.readH k h

theorem sub_ok (e : Data g h z u D) (σ : Fin 6 → Fin m) :
    Cost g (subF d k σ) (entry z u D) (window D.flat σ) (subW k) (subH k h) := by
  unfold subW
  rw [show 13 = Fintype.card (Ax 6) by rw [Read.ax_card]]
  exact Cost.matrix (fun i j => Book.read_direct e.reads (Play.lift σ i) (Play.lift σ j))

end Rank2.Expose.Device

