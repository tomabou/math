import NR53.PackGrid
import NR53.ExtractUnits
import NR53.LooseNumber

set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}

namespace Board
variable (x : Board)

def unitTest_lit (i : ℕ) := x.unitTest i && x.row i
def units_lit := enumerate x.unitTest_lit x.n
def bloom (g : Grid F) : Rack.Loom F :=
  (((x.shared.1,x.hubs.1,x.pure.1,x.units_lit.1),g,
    x.sharedData id,x.pureData id,x.units_lit.2))
theorem listed_units_lit : Listed x.units_lit (fun i : Fin x.n => x.unitTest_lit i.val = true) :=
  listed _ fun _ => Iff.rfl

end Board

section
open Rack Recovery.Extract
variable {g : Grid F}
namespace Ready
variable (h : Ready x R S)

section

include h
theorem outside_lit {i : Fin x.n} : x.unitTest_lit i.val = true ↔
    (R.ofAxis i ∉ S ∧ i ≠ center R i) ∧ x.row i.val = true := by
  rw [Board.unitTest_lit, Bool.and_eq_true,h.outside]

theorem numbered_lit (g : Grid F) : Nonempty ((x.bloom g).Index h.fan) := by
  apply Loom.indexed
  intro i
  change _ = (x.sharedData id i.val).2.1
  exact (congrArg Prod.fst (congrArg Prod.snd (h.record id i))).symm

def solo_lit (_h : Ready x R S) (i : (x.bloom g).Leftovers) : Fin x.n :=
  x.listed_units_lit.atId ((x.bloom g).position i)

theorem solo_out_lit (i : (x.bloom g).Leftovers) : R.ofAxis (h.solo_lit i) ∉ S :=
  (h.outside_lit.mp (x.listed_units_lit.hit ((x.bloom g).position i))).1.1

theorem solo_inj_lit (g : Grid F) : Function.Injective (h.solo_lit (g:=g)) :=
  fun _ _ e => (x.bloom g).position_bij.1 (x.listed_units_lit.inj e)

theorem duet_lit {i : Fin x.pure.1 × Bool} {j : (x.bloom g).Leftovers} :
    h.endpoints i ≠ h.solo_lit j := by
  intro e
  have p : R.ofAxis (h.endpoints i) ∈ S := by rw [h.pair_center]; exact (h.lone _).1
  exact h.solo_out_lit j (e ▸ p)

def rack_lit (h : Ready x R S) (o : (x.bloom g).Index h.fan) :
    ArrayFor h.fan (Fin (x.bloom g).c) (x.bloom g).tray where
  pair := o.number
  free := Sum.elim h.endpoints (h.solo_lit (g:=g))
  inj := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (h.ends e)
    · exact (h.duet_lit (i:=i) (j:=j) e).elim
    · exact (h.duet_lit (i:=j) (j:=i) e.symm).elim
    · exact congrArg Sum.inr (h.solo_inj_lit g e)
  separate := by
    rintro i (j|j) e
    · exact h.separate i j e
    · change x.pos i = h.solo_lit j at e
      exact h.solo_out_lit j (e ▸ (h.solid i).1)

theorem fit_lit (o : (x.bloom g).Index h.fan) :
    Allocation (x:=x.bloom g) (d:=h.fan) R S (h.rack_lit o) h.owners := ⟨h.scope,h.solo_out_lit⟩

end

/-! An explicit root contact array and singleton colors suffice for both the solver and its reverse decoding. -/
section
variable {h}

structure Access (h : Ready x R S) (g : Grid F) : Prop where
  same : ∀ i j : Fin x.n, x.row i.val = x.row j.val → D.B i j = 0
  cell : ∀ i j : Fin x.n, x.row i.val = true → x.row j.val = false → g i.val j.val = D.B i j


variable (r : Access h g)

def format_lit (r : Access h g) :
    Format (Fin x.n) (Key (Fin (x.bloom g).a) (Fin (x.bloom g).h)) F D.B (x.bloom g).2.1 where
  row i := x.row i.val
  idx := Fin.val
  aux := (x.bloom g).key
  inj := (x.bloom g).key_inj
  same := r.same
  cell := r.cell

theorem describes_lit (o : (x.bloom g).Index h.fan) :
    Loom.Describes (x.bloom g) h.fan o (h.rack_lit o) (format_lit r) := by
  refine ⟨rfl,rfl,fun _ => rfl,fun i => h.record id i,
    fun i b => ⟨h.pure_col (i,b),h.pair_entry id i b⟩,?_⟩
  intro i
  have e := h.outside_lit.mp (x.listed_units_lit.hit ((x.bloom g).position i))
  exact ⟨e.2,rfl⟩

end

end Ready
end

section
open Rack
namespace Ready
variable (h : Ready x R S)
include h
theorem compact_lit (g : Grid F) :
    (x.bloom g).r ≤ 5*(marked x).card ∧ (x.bloom g).p ≤ 4*x.n ∧
      Ordinary.spanSize (x.bloom g).baseInput ≤ 13*x.n := by
  have v : (x.bloom g).s ≤ (marked x).card := by
    have w := bound (h.solo_inj_lit g) (fun i =>
      (h.outside_lit.mp (x.listed_units_lit.hit ((x.bloom g).position i))).2)
    rwa [Fintype.card_congr (x.bloom g).numbering,Fintype.card_fin] at w
  have a : (x.bloom g).a ≤ x.n := x.listed_shared.le
  have c : (x.bloom g).c ≤ x.n := x.listed_pure.le
  have f : (marked x).card ≤ x.n := by simpa using card_le_univ (marked x)
  have t : (x.bloom g).h ≤ (marked x).card := h.count_hubs
  have b : (x.bloom g).b ≤ (marked x).card := h.count_rows g
  change _ ∧ _ ∧ (x.bloom g).r + 2*(x.bloom g).p ≤ _
  unfold Loom.r Loom.k Loom.p
  omega

end Ready

end

end NR53.Packing

