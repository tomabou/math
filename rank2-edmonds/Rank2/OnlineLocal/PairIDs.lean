import Rank2.OnlineLocal.IterateCode
import Rank2.Auto.Emit
import Rank2.Index.Right

/-! Static gate builders use two label procedures and three rounds
of dictionary writes and lookups. The dictionary is initialized only
once, and a write is paid even if the same key was seen before. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal
open Online
variable {d m n : ℕ}

structure Tagger (d n : ℕ) where
  labels : Guard (Fast.Labels d n)
  run : EC labels.spec 2048 32

namespace Tagger

def empty (n : ℕ) (W : Wire) : EC (Keys.blank n (A:=W)) 64 2 := by emit_ec

def fill (i : Fin n) : EC (Keys.fill i) 64 2 := by emit_ec

theorem fill_step (i : Fin n) : EC.Pays (Keys.fill i) 1 :=
  (EC.Pays.write _ _ _).right

def gather (n : ℕ) : EC (Keys.gather n) 67 4 := by emit_ec

@[noinline,nospecialize] def fillSweep (p : Guard (Fin n → Code (Keys.Pairs n) (Keys.Pairs n)))
    (e : ∀ i, EC (p.spec i) 64 2) (h : ∀ i, EC.Pays (p.spec i) 1) :
    EC (Code.loop p.spec (List.finRange n)) 67 1 := by
  exact (EC.throughPaid e id h).relabel (by rw [List.ofFn_id])

def fuse (n : ℕ) : EC (Keys.fuse n) 2048 6 :=
  by
    let r := Guard.call (P:=fun p : Fin n → Code (Keys.Pairs n) (Keys.Pairs n) =>
      (∀ i, EC (p i) 64 2) → (∀ i, EC.Pays (p i) 1) →
      EC (Code.loop p (List.finRange n)) 67 1)
      fillSweep (@Keys.fill n) fill fill_step
    exact (r.seq (gather n)).mono (by decide) le_rfl

def triple (n : ℕ) : EC (Keys.trifold n) 2048 64 := by emit_ec [fuse]

def pivot (d : ℕ) (i : Fin n) : EC (Keys.pivot d i) 128 0 := by emit_ec
def name (d : ℕ) (b : Bool) (i : Fin n) : EC (Keys.name d b i) 128 0 := by emit_ec [@pivot]

def tag (e : Tagger d n) (b : Bool) :
    EC (Keys.tag e.labels.spec b) 2048 39 :=
  (EC.pair (.seq .fst .fst)
    (EC.tab (fun i => (name d b i).mono (d:=2048) (by decide) le_rfl)
      (by rw [show Listing.fee (Fin n) = 1 from rfl];decide))).seq e.run

def gate (e : Tagger d n) : EC (Keys.gate e.labels.spec) 2048 192 := by
  emit_ec [@tag,triple,@pivot]

end Tagger
end Rank2.OnlineLocal
