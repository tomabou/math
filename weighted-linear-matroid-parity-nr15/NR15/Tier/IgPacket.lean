import NR15.Tier.IcPlace
import NR53.PackPlan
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

def Board.cover_lit (x : Board) (g : Grid F) (v : Mem ℤ) (a : Mem Pointer) : Page F :=
  ((x.n,0,true),blankHead g,((fun _ => 0),fun _ => 0),x.deck v id,
    x.positions_lit (x.bloom g).k,a)

def Board.packet_lit (x : Board) (g : Grid F) (r : Register F) (t : ℕ) : Argument F :=
  ((r.1,(true,t,0),store r.2.2.2 t (x.cover_lit g r.2.1 r.2.2.1)),fun _ => 0)

namespace Board
variable (x : Board) (g : Grid F) (r : Register F) (t : ℕ)
theorem located_lit : page (x.packet_lit g r t) = x.cover_lit g r.2.1 r.2.2.1 := store_same r.2.2.2 t (x.cover_lit g r.2.1 r.2.2.1)

theorem size_at_lit : Book.size (x.packet_lit g r t) = x.n := by rw [Book.size,x.located_lit];rfl
theorem sheet_at_lit : sheet (x.packet_lit g r t) = x.deck r.2.1 id := by rw [sheet,x.located_lit];rfl
theorem input_at_lit : input (x.packet_lit g r t) = blankHead g := by rw [input,x.located_lit];rfl
theorem place_at_lit : selector (x.packet_lit g r t) = x.positions_lit (x.bloom g).k := by
  rw [selector,x.located_lit];rfl
theorem link_at_lit : link (x.packet_lit g r t) = r.2.2.1 := by rw [link,x.located_lit];rfl
theorem root_at_lit : root (x.packet_lit g r t) = true := by rw [root,x.located_lit];rfl

end Board

namespace Ready
variable {h : Ready x R S}

theorem table_lit (r : Register F) (t : ℕ) (u : Access h g) (o : (x.bloom g).Index h.fan) :
    Table (D:=D) (x:=x.bloom g) (d:=h.fan) (x.packet_lit g r t) (h.rack_lit o) (format_lit u) := by
  refine ⟨h.keys_lit o (x.size_at_lit g r t) (x.place_at_lit g r t),?_,?_,?_⟩
  · rw [x.input_at_lit];rfl
  · rw [x.sheet_at_lit]; exact (reads x r.2.1 id).row
  · rw [x.sheet_at_lit]; exact (reads x r.2.1 id).num

end Ready

end NR53.Packing

