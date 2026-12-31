import NR53.PackCard
import NR53.PackKey
import NR53.ExtractWeighted

/-! A root needs only the contact grid, price array, support selectors and links. Its virtual support is supplied by the ordinary invocation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
open Recovery Rack
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
open Recovery.Book Recovery.Extract
variable {g : Grid F} {p m : ℕ} {a : Mem Pointer} {B : Recovery.Book F}
abbrev Register (F : Type) := (ℕ × ℕ) × Mem ℤ × Mem Pointer × Recovery.Book F

def blankHead (g : Grid F) : Heavy F :=
  ((0,0),(1,1),(0,0,0),g,fun _ => (0,false,0),fun _ => 0,fun _ => (false,0))

def Board.cover (x : Board) (g : Grid F) (v : Mem ℤ) (a : Mem Pointer) : Page F :=
  ((x.n,0,true),blankHead g,((fun _ => 0),fun _ => 0),x.deck v id,
    x.positions (x.loom g).k,a)

def Board.packet (x : Board) (g : Grid F) (r : Register F) : Argument F :=
  ((r.1,(true,0,0),store r.2.2.2 0 (x.cover g r.2.1 r.2.2.1)),fun _ => 0)

namespace Board
variable (x : Board) (g : Grid F) (r : Register F)
theorem located : page (x.packet g r) = x.cover g r.2.1 r.2.2.1 := store_same r.2.2.2 0 (x.cover g r.2.1 r.2.2.1)

theorem size_at : Book.size (x.packet g r) = x.n := by rw [Book.size,x.located];rfl
theorem sheet_at : sheet (x.packet g r) = x.deck r.2.1 id := by rw [sheet,x.located];rfl
theorem input_at : input (x.packet g r) = blankHead g := by rw [input,x.located];rfl
theorem place_at : selector (x.packet g r) = x.positions (x.loom g).k := by
  rw [selector,x.located];rfl
theorem link_at : link (x.packet g r) = r.2.2.1 := by rw [link,x.located];rfl
theorem root_at : root (x.packet g r) = true := by rw [root,x.located];rfl

end Board

namespace Ready
variable {h : Ready x R S}

theorem table (r : Register F) (u : Shown h g) (o : (x.loom g).Index h.fan) :
    Table (D:=D) (x:=x.loom g) (d:=h.fan) (x.packet g r) (h.rack o) (format u) := by
  refine ⟨h.keys o (x.size_at g r) (x.place_at g r),?_,?_,?_⟩
  · rw [x.input_at];rfl
  · rw [x.sheet_at]; exact (reads x r.2.1 id).row
  · rw [x.sheet_at]; exact (reads x r.2.1 id).num

end Ready

end NR53.Packing
