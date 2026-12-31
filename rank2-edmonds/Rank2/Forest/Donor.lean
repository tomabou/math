import Rank2.Forest.Depth
import Rank2.Forest.TurnPeak

/-! Each new component reuses the unique old component that occupies
more than half of it, if there is one. Its remaining sites have either
just become active or crossed a logarithmic size threshold. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal Charge Space
open scoped Classical

variable {m p w s : ℕ} {Y Z : Memory m p} {f : Y.nodes → Z.nodes}
    {i : Y.nodes} {j : Z.nodes} {v : Fin m}

def Memory.portion (Y : Memory m p) : Option Y.nodes → Support m
  | none => fun _ => false
  | some i => Y.forest.set i

def majority (f : Y.nodes → Z.nodes) (j : Z.nodes) (i : Y.nodes) :=
  f i = j ∧ count (Z.forest.set j) < 2*count (Y.forest.set i)

def donor (f : Y.nodes → Z.nodes) (j : Z.nodes) : Option Y.nodes :=
  if h : ∃ i, majority f j i then some h.choose else none

namespace Charge.Carries

theorem donated (hc : Carries Y.forest Z.forest f) (j : Z.nodes) :
    Inside (Y.portion (donor f j)) (Z.forest.set j) := by
  unfold donor
  split
  · next h =>
    obtain ⟨he,_⟩ := h.choose_spec
    have hr := hc.move h.choose
    rw [he] at hr
    exact hr
  · exact fun _ h => nomatch h

theorem two_children (hc : Carries Y.forest Z.forest f)
    {t : Y.nodes} (hi : f i = j) (ht : f t = j) (hn : i ≠ t) :
    count (Y.forest.set i) + count (Y.forest.set t) ≤ count (Z.forest.set j) := by
  have hp : Inside (Y.forest.set i) (Z.forest.set j) := hi ▸ hc.move _
  have hq : Inside (Y.forest.set t) (Z.forest.set j) := ht ▸ hc.move _
  rw [active_change hp]
  apply Nat.add_le_add_left
  rw [count,← Fintype.card_subtype]
  let a : {v // Y.forest.set t v = true} → Added (Y.forest.set i) (Z.forest.set j) :=
    fun v => ⟨v.val,Y.cover.apart t i hn.symm _ v.property,hq _ v.property⟩
  exact Fintype.card_le_of_injective a
    (fun _ _ h => Subtype.ext (congrArg (Subtype.val : Added (Y.forest.set i) (Z.forest.set j) → Fin m) h))

theorem donor_eq (hc : Carries Y.forest Z.forest f)
    (hi : majority f j i) : donor f j = some i := by
  have h : ∃ i, majority f j i := ⟨i,hi⟩
  rw [donor,dite_eq_left h]
  have hh := h.choose_spec
  exact congrArg some (by_contra fun hn => by
    have := hc.two_children hh.1 hi.1 hn
    have := hh.2
    have := hi.2
    omega)

theorem outside (hc : Carries Y.forest Z.forest f)
    (hv : Z.forest.set j v = true) (hn : Y.portion (donor f j) v = false) :
    (Y.forest.active v = false ∧ Z.forest.active v = true) ∨ rise Y Z v = true := by
  cases he : Y.forest.active v
  · exact Or.inl ⟨rfl,Z.cover.inside _ _ hv⟩
  obtain ⟨i,hi⟩ := Y.cover.cover _ he
  have hs := Z.cover.unique (hc.move i v hi) hv
  refine Or.inr (double_rise hi hv (le_of_not_gt fun hh => ?_))
  rw [hc.donor_eq (show majority f j i from ⟨hs,hh⟩),Memory.portion,hi] at hn
  contradiction

theorem donors (hc : Carries Y.forest Z.forest f) (j : Z.nodes) :
    Fintype.card (Added (Y.portion (donor f j)) (Z.forest.set j)) ≤
      added Y Z + number (rise Y Z) := by
  let A := Added (Y.portion (donor f j)) (Z.forest.set j)
  let B := Added Y.forest.active Z.forest.active
  let C := {v // rise Y Z v = true}
  have he (v : A) := hc.outside (j := j) v.property.2 v.property.1
  let a : A → B ⊕ C := fun v =>
    if h : rise Y Z v.val = true then .inr ⟨v.val,h⟩
    else .inl ⟨v.val,(he v).resolve_right h⟩
  have ha : Function.Injective a := by
    intro v t h
    have hu (w : A) : Sum.elim (Subtype.val : B → Fin m) (Subtype.val : C → Fin m)
        (a w) = w.val := by unfold a; split <;> rfl
    exact Subtype.ext (by rw [←hu v,h,hu])
  simpa only [Fintype.card_sum,added,number,C,B,A,Added,Fintype.card_subtype] using
    Fintype.card_le_of_injective a ha

end Charge.Carries

theorem Account.additional (hc : Account Y Z f w s) (j : Z.nodes) :
    Fintype.card (Added (Y.portion (donor f j)) (Z.forest.set j)) ≤ drop Y Z := by
  apply (hc.carry.donors j).trans
  have := hc.cost
  omega

end Rank2.Forest
