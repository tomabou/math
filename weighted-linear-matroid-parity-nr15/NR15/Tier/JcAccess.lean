import NR15.Tier.IgPacket
import NR15.Tier.IdChoice
import NR53.ExtractPossible
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing
open Matrix Finset
variable {F : Type} [Field F]
open Recovery Rack Recovery.Book Recovery.Extract
open Skew Skew.Hubs Skew.Fan Force Front
variable {x : Board} {U H : Type} {D : Skew.Family F (Fin x.n) U} {R : Hubs D H}
  {S : Set H} {i j : Fin x.n}
variable {π σ : Fin x.n → ℤ} {v : Mem ℤ} {c : Mem ℕ} {d : Deck}
variable {g : Grid F} {t : ℕ} {r : Register F} {z : Region} {f : ℕ → Option z.H}
  {y : Ordinary.Answer}
open Wedge Recover
variable [DecidableEq F] {Q : H → Tagged F (Fin x.n) (Fin r.1.2)}
  {cost : Fin r.1.2 → ℤ} {A : Form F (Fin x.n → F)} {L : H → Set (Fin r.1.2)}


def Board.available (x : Board) : Finset (Fin x.n) :=
  Finset.univ.filter (fun i => x.unitTest_lit i.val)

def Board.chosenUnits (x : Board) (b : Argument F) :=
  tab false x.n (fun j => x.unitTest_lit j && (sheet b).used j)

namespace Ready
variable {h : Ready x R S} {Z : Finset (Fin x.n)}

theorem openAt (h : Ready x R S) (o : (x.bloom g).Index h.fan) (i : Fin x.n) :
    i ∈ x.available ↔ ∃ j, Extract.singlesAt (x:=x.bloom g) (d:=h.fan) (h.rack_lit o) j = i := by
  constructor
  · intro l
    obtain ⟨j,v⟩ := x.listed_units_lit.onto i (mem_filter.mp l).2
    obtain ⟨k,u⟩ := (x.bloom g).position_bij.2 j
    exact ⟨k,(congrArg x.listed_units_lit.atId u).trans v⟩
  rintro ⟨j,rfl⟩
  exact mem_filter.mpr ⟨mem_univ _,x.listed_units_lit.hit ((x.bloom g).position j)⟩

theorem refusal [Fintype U] (a : Access h g) (o : (x.bloom g).Index h.fan)
    (m : (x.bloom g).r < (x.bloom g).report.1 ∨ (x.bloom g).r = 0)
    (z : Z ⊆ x.available) (u : Z.Nonempty)
    (q : ∃ v, Mix (virtuals R) S v ∧ testAxes (matrixForm D.form) Z v ≠ 0) : False := by
  let p := x.bloom g
  let w := h.rack_lit o
  let l := loose p.r p.k
  let K := (univ.filter (fun j : ↥l => Extract.singlesAt (x:=x.bloom g) (d:=h.fan) w j ∉ Z)).image Subtype.val
  have b : K ⊆ l := by
    intro i e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact j.property
  have r : removed (Extract.singlesAt (x:=x.bloom g) (d:=h.fan) w) K = Z := by
    ext i
    rw [removed_iff]
    constructor
    · rintro ⟨j,c,rfl⟩
      by_contra g
      exact c (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,g⟩,rfl⟩)
    intro e
    obtain ⟨j,rfl⟩ := (h.openAt o i).mp (z e)
    refine ⟨j,?_,rfl⟩
    intro y
    obtain ⟨i,t,v⟩ := mem_image.mp y
    obtain rfl := Subtype.ext v
    exact (mem_filter.mp t).2 e
  have d : K.card < l.card := by
    apply card_lt_card
    refine ⟨b,?_⟩
    intro h
    obtain ⟨i,e⟩ := u
    rw [←r,removed_iff] at e
    obtain ⟨j,u,_⟩ := e
    exact u (h j.property)
  have k := Loom.loose_count p
  change K.card < (loose p.r p.k).card at d
  rw [k] at d
  have v : 0 < (x.bloom g).r := by
    change K.card < (x.bloom g).s at d
    unfold Loom.r
    omega
  rw [←r] at q
  have g := (h.fit_lit o).possible (e:=Equiv.refl ↥l) (fun _ => rfl) q
  have y := (describes_lit a o).failure D.form v (m.resolve_right v.ne') _ g
  rw [carry_count b] at y
  exact (not_lt.mpr y) d

theorem units_read (a : Access h g) (o : (x.bloom g).Index h.fan) (r : Register F)
    (t : ℕ) (y : Ordinary.Answer) (i : Fin x.n) :
    x.chosenUnits (feed (x.packet_lit g r t) y) i.val = true ↔
    i ∈ Extract.fixed (x:=x.bloom g) (d:=h.fan) (h.rack_lit o) y := by
  rw [Board.chosenUnits,tab_in _ _ i.isLt,Bool.and_eq_true,sheet_feed,
    (Ready.table_lit r t a o).read,Extract.union (x:=x.bloom g) (d:=h.fan) (a:=h.rack_lit o) (y:=y)]
  constructor
  · rintro ⟨e,b⟩
    apply b.resolve_right
    intro g
    exact (h.outside_lit.mp e).1.1 ((h.fit_lit o).inside g)
  intro e
  refine ⟨?_,.inl e⟩
  obtain ⟨j,_,rfl⟩ := fixed_iff.mp e
  exact x.listed_units_lit.hit ((x.bloom g).position j)

theorem units_offered (h : Ready x R S) (o : (x.bloom g).Index h.fan) (y : Ordinary.Answer) :
    Extract.fixed (x:=x.bloom g) (d:=h.fan) (h.rack_lit o) y ⊆ x.available := by
  intro i e
  obtain ⟨j,_,rfl⟩ := fixed_iff.mp e
  exact (h.openAt o _).mpr ⟨j,rfl⟩

end Ready
end NR53.Packing
