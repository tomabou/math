import NR53.GroveRegion

/-! A descendant family is a grove on the rows of the chosen support. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Packing.Grove
open Finset Contacts Recovery
open scoped Classical
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
variable {M : Finset I} {A B : K → Finset I} {b : K → Bool} {x y z : K} {i : I} 
  {u v w : K × Bool} (h : Grove M A B b)
include h

theorem local_classes (y : K) :
    Fintype.card {x // B x ⊆ B y} ≤ 4*(B y ∩ M).card + 2 := by
  let J := {x // B x ⊆ B y}
  have cut (X : Finset I) (e : X ⊆ B y) : X ∩ (B y ∩ M) = X ∩ M := by
    rw [← inter_assoc,inter_eq_left.mpr e]
  have g : Grove (B y ∩ M) (fun x : J => A x.val) (fun x : J => B x.val)
      (fun x : J => b x.val) := by
    refine ⟨fun _ => h.sub _,?_,?_,?_⟩
    · intro x
      rw [cut _ ((h.sub _).trans x.property),cut _ x.property,h.fix]
    · intro x
      rw [cut _ x.property]
      exact h.pos _
    · intro x z i a d
      rw [cut _ x.property,cut _ z.property]
      exact (h.compare _ _ _ a d).imp_left Subtype.ext
  exact g.few

theorem family_below (v : K × Bool) :
    (Recovery.below (zoneSet M A B b) (some v)).card ≤ 12 *
      mass (rows (marks K M) (zoneSet M A B b) (some v)) := by
  let J := {x // B x ⊆ B v.1}
  let f : J × Bool → Vertex K := fun x => some (x.1.val,x.2)
  have a : Recovery.below (zoneSet M A B b) (some v) ⊆ univ.image f := by
    intro x d
    obtain _ | r := x
    · exact False.elim (belongs.mp (mem_below.mp d (show Sum.inr none ∈
        zoneSet M A B b (none : Vertex K) by simp [zoneSet])))
    have e := (h.inclusion.mp (mem_below.mp d)).1
    exact mem_image.mpr ⟨(⟨r.1,e⟩,r.2),mem_univ _,rfl⟩
  apply ((card_le_card a).trans card_image_le).trans
  rw [mass,on_layer,card_univ,Fintype.card_prod,Fintype.card_bool]
  have : Fintype.card J ≤ 4*(B v.1 ∩ M).card+2 := h.local_classes _
  omega

theorem local_bound {t : K → Option K} (p : ∀ x, Picks M B b x (t x))
    (z : Vertex K) :
    let R := h.region p z
    (Recovery.below R.S R.x).card ≤ 12*mass (rows R.M R.S R.x) := by
  cases z with
  | some y => exact h.family_below y
  | none =>
    apply (card_le_univ _).trans
    suffices s : rows (marks K M) (zoneSet M A B b) none = marks K M by
      change Fintype.card (Vertex K) ≤ 12*mass (rows (marks K M) (zoneSet M A B b) none)
      rw [s]
      exact h.count
    simp [rows,zoneSet]

end NR53.Packing.Grove
