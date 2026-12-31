import NR53.PackRecords
import NR53.ExtractUnits
import NR53.LooseNumber

/-! Free singleton slots and pure column pairs use disjoint physical axes. The same fan gives the row numbering for the root solver and the recovery map. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}

section
open Rack Recovery.Extract
variable {g : Grid F}
namespace Ready
variable (h : Ready x R S)

section

include h
theorem numbered (g : Grid F) : Nonempty ((x.loom g).Index h.fan) := by
  apply Loom.indexed
  intro i
  change _ = (x.sharedData id i.val).2.1
  exact (congrArg Prod.fst (congrArg Prod.snd (h.record id i))).symm

def solo (_h : Ready x R S) (i : (x.loom g).Leftovers) : Fin x.n :=
  x.listed_units.atId ((x.loom g).position i)

theorem solo_out (i : (x.loom g).Leftovers) : R.ofAxis (h.solo i) ∉ S :=
  (h.outside.mp (x.listed_units.hit ((x.loom g).position i))).1

theorem solo_inj (g : Grid F) : Function.Injective (h.solo (g:=g)) :=
  fun _ _ e => (x.loom g).position_bij.1 (x.listed_units.inj e)

theorem duet {i : Fin x.pure.1 × Bool} {j : (x.loom g).Leftovers} :
    h.endpoints i ≠ h.solo j := by
  intro e
  have p : R.ofAxis (h.endpoints i) ∈ S := by rw [h.pair_center]; exact (h.lone _).1
  exact h.solo_out j (e ▸ p)

def rack (h : Ready x R S) (o : (x.loom g).Index h.fan) :
    ArrayFor h.fan (Fin (x.loom g).c) (x.loom g).tray where
  pair := o.number
  free := Sum.elim h.endpoints (h.solo (g:=g))
  inj := by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (h.ends e)
    · exact (h.duet (i:=i) (j:=j) e).elim
    · exact (h.duet (i:=j) (j:=i) e.symm).elim
    · exact congrArg Sum.inr (h.solo_inj g e)
  separate := by
    rintro i (j|j) e
    · exact h.separate i j e
    · change x.pos i = h.solo j at e
      exact h.solo_out j (e ▸ (h.solid i).1)

theorem fit (o : (x.loom g).Index h.fan) :
    Allocation (x:=x.loom g) (d:=h.fan) R S (h.rack o) h.owners := ⟨h.scope,h.solo_out⟩

end

/-! An explicit root contact array and singleton colors suffice for both the solver and its reverse decoding. -/
section
variable {h}

structure Shown (h : Ready x R S) (g : Grid F) : Prop where
  same : ∀ i j : Fin x.n, x.row i.val = x.row j.val → D.B i j = 0
  cell : ∀ i j : Fin x.n, x.row i.val = true → x.row j.val = false → g i.val j.val = D.B i j
  unit : ∀ i : Fin x.n, R.ofAxis i ∉ S → i ≠ center R i → x.row i.val = true

variable (r : Shown h g)

def format (r : Shown h g) :
    Format (Fin x.n) (Key (Fin (x.loom g).a) (Fin (x.loom g).h)) F D.B (x.loom g).2.1 where
  row i := x.row i.val
  idx := Fin.val
  aux := (x.loom g).key
  inj := (x.loom g).key_inj
  same := r.same
  cell := r.cell

theorem describes (o : (x.loom g).Index h.fan) :
    Loom.Describes (x.loom g) h.fan o (h.rack o) (format r) := by
  refine ⟨rfl,rfl,fun _ => rfl,fun i => h.record id i,
    fun i b => ⟨h.pure_col (i,b),h.pair_entry id i b⟩,?_⟩
  intro i
  have e := h.outside.mp (x.listed_units.hit ((x.loom g).position i))
  exact ⟨r.unit _ e.1 e.2,rfl⟩

end

end Ready
end

/-! Each packed group has a distinct physical row. Free singletons, row slots and selector pairs together have at most five times the original number of rows. -/
section
open Rack

def marked (x : Board) : Selection x.n := univ.filter fun i : Fin x.n => x.row i.val

omit [Field F] in
theorem bound {Y : Type} [Fintype Y] {f : Y → Fin x.n}
    (h : Function.Injective f) (p : ∀ i, x.row (f i).val = true) :
    Fintype.card Y ≤ (marked x).card := by
  let g : Y → ↥(marked x) := fun i => ⟨f i,mem_filter.mpr ⟨mem_univ _,p i⟩⟩
  simpa using Fintype.card_le_of_injective g
    (fun _ _ e => h (congrArg Subtype.val e))

namespace Ready
variable (h : Ready x R S)
include h

theorem named_row (k : Fin x.hubs.1) :
    ∃ i : Fin x.n, center R i = x.name k ∧ x.row i.val = true ∧ R.ofAxis i ∈ S := by
  have p : x.leader (x.name k).val = true := x.listed_hubs.hit k
  simp only [Board.leader,Board.actual,Bool.and_eq_true,h.live,h.head,h.busy] at p
  obtain ⟨⟨v,i,e,t⟩,w⟩ := p
  exact ⟨i,(center_eq.mpr e).trans w,t,e.symm ▸ v⟩

theorem count_hubs : x.hubs.1 ≤ (marked x).card := by
  choose g u v _ using h.named_row
  have m : Function.Injective g := by
    intro i j e
    exact x.listed_hubs.inj ((u i).symm.trans ((congrArg (center R) e).trans (u j)))
  simpa using bound m v

theorem count_rows (g : Grid F) : (x.loom g).b ≤ (marked x).card := by
  obtain ⟨o⟩ := h.numbered g
  have t := bound (x.listed_shared.inj.comp (Subtype.val_injective.comp o.order.symm.injective))
    (fun i => (o.order.symm i).property)
  rwa [Fintype.card_fin] at t

theorem compact {g : Grid F} (r : Shown h g) :
    (x.loom g).r ≤ 5*(marked x).card ∧ (x.loom g).p ≤ 4*x.n ∧
      Ordinary.spanSize (x.loom g).baseInput ≤ 13*x.n := by
  have v : (x.loom g).s ≤ (marked x).card := by
    have w := bound (h.solo_inj g) (fun i =>
      r.unit _ (h.solo_out i) (h.outside.mp (x.listed_units.hit ((x.loom g).position i))).2)
    rwa [Fintype.card_congr (x.loom g).numbering,Fintype.card_fin] at w
  have a : (x.loom g).a ≤ x.n := x.listed_shared.le
  have c : (x.loom g).c ≤ x.n := x.listed_pure.le
  have f : (marked x).card ≤ x.n := by simpa using card_le_univ (marked x)
  have t : (x.loom g).h ≤ (marked x).card := h.count_hubs
  have b := h.count_rows g
  change _ ∧ _ ∧ (x.loom g).r + 2*(x.loom g).p ≤ _
  unfold Loom.r Loom.k Loom.p
  omega

end Ready

end

end NR53.Packing
