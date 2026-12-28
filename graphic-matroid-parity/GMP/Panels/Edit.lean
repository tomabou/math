import GMP.Panels.Balance
import GMP.Panels.Interface

/-!
# Synchronous edits of the two representations

The numerical directory receives exactly the labels chosen by the
registry code, including the orientation of a small-to-large merge.
A level can be represented by any subset of the global row interval.
Only the array positions and the integer level are runtime inputs.
-/

namespace GMP.Panels.Colors

open GMP.Cost Dispatch

variable {S : Type} {n : ℕ} (q : Directory S)

abbrev Desk (S : Type) := S × Store

def discard (p : Desk S × Delete) : Run (Desk S) :=
  Cost.bind (frame erase ((p.1.1,p.2),p.1.2,p.2.2)) fun t =>
  let z := frame q.erase.run (t.2,t.1)
  ((z.1.2,z.1.1),z.2)

def unite (p : Desk S × Keys) : Run (Desk S) :=
  Cost.bind (frame balance ((p.1.1,p.2.1),p.1.2,p.2.2)) fun t =>
  let z := frame q.merge.run (t.2.2,t.1.1,t.1.2,t.2.1)
  ((z.1.2,z.1.1),z.2)

theorem discard_checked : Checked Bit (discard q) := by
  certify_cost [Checked.frame (W := S × Delete) erase_checked,
    Checked.frame (W := Store) q.erase.checked]

theorem unite_checked : Checked Bit (unite q) := by
  certify_cost [Checked.frame (W := S × ℕ) balance_checked,
    Checked.frame (W := Store) q.merge.checked]

/-- The directory's representation invariant is required only when
the indexed numerical rectangles are fixed. A pivot changes them. -/
structure Catalog (n : ℕ) where
  level : Fin n → ℕ
  valid : Front (Fin n) → S → Prop
  credit : Front (Fin n) → S → ℕ
  price : ℕ
  remove : ∀ u s, valid u s → ∀ i, u.keep i = true →
    let z := q.erase.run (s,level i,i.val)
    valid (u.erase i) z.1 ∧ z.2 + credit (u.erase i) z.1 ≤ credit u s + price
  combine : ∀ u s, valid u s → ∀ i j, u.Request i j → level i = level j →
    let z := q.merge.run (s,level i,(u.tint j).val,(u.tint i).val)
    valid (u.join i j) z.1 ∧ z.2 + credit (u.join i j) z.1 ≤ credit u s + price

variable {q} (C : Catalog q n)

def reserve (u : Front (Fin n)) :=
  5 * u.relabel + (C.price + 9) * u.represented.card

def potential (u : Front (Fin n)) (s : Desk S) :=
  C.credit u s.1 + reserve C u

structure Fits (u : Front (Fin n)) (s : Desk S) : Prop where
  roster : Rep u s.2
  service : C.valid u s.1
  same : ∀ i j, u.tint i = u.tint j → C.level i = C.level j

theorem reserve_le (u : Front (Fin n)) :
    reserve C u ≤ 5 * (n * n.log2) + (C.price + 9) * n := by
  have size := u.relabel_le
  have count := Finset.card_le_univ u.represented
  rw [Fintype.card_fin] at size count
  exact Nat.add_le_add (Nat.mul_le_mul_left _ size) (Nat.mul_le_mul_left _ count)

variable {C} {s : Desk S} {u : Front (Fin n)} {i j : Fin n}

theorem Fits.discard_base (h : Fits C u s) (hi : u.keep i = true) :
    let z := discard q (s,C.level i,i.val)
    Fits C (u.erase i) z.1 ∧
    z.2 + C.credit (u.erase i) z.1.1 ≤ C.credit u s.1 + (C.price+4) := by
  obtain ⟨valid,cost⟩ := C.remove u _ h.service i hi
  refine ⟨⟨h.roster.erase _,valid,h.same⟩,?_⟩
  change 3 + (q.erase.run (s.1,C.level i,i.val)).2 + 1 +
    C.credit _ (q.erase.run (s.1,C.level i,i.val)).1 ≤ _
  omega

theorem Fits.discard (h : Fits C u s) (hi : u.keep i = true) :
    let z := Colors.discard q (s,C.level i,i.val)
    Fits C (u.erase i) z.1 ∧
    z.2 + potential C (u.erase i) z.1 ≤ potential C u s + (C.price+4) := by
  refine ⟨(h.discard_base hi).1,?_⟩
  have cost := (h.discard_base hi).2
  have p := u.refines_erase i
  have a := u.relabel_mono _ p
  have b := Nat.mul_le_mul_left (C.price+9) (Finset.card_le_card (u.represented_mono (u.erase i) rfl p))
  dsimp only [potential,reserve]
  omega

theorem Fits.levels (h : Fits C u s) (loc : C.level i = C.level j) (a b : Fin n)
    (eq : (u.balance i j).tint a = (u.balance i j).tint b) : C.level a = C.level b := by
  rcases Front.join_tint (u.balance_same eq) with same | ⟨l,r⟩
  · exact h.same _ _ same
  rcases l with l|l <;> rcases r with r|r <;>
    rw [h.same _ _ l,h.same _ _ r]
  exacts [loc,loc.symm]

theorem Fits.oriented (h : Fits C u s) (req : u.Request i j) (loc : C.level i = C.level j) :
    let p := u.orient i j
    let z := q.merge.run (s.1,C.level i,(u.tint p.2).val,(u.tint p.1).val)
    C.valid (u.balance i j) z.1 ∧ z.2 + C.credit (u.balance i j) z.1 ≤
        C.credit u s.1 + C.price := by
  dsimp only [Front.balance]
  rcases u.oriented i j with e|e <;> rw [e]
  · exact C.combine u _ h.service i j req loc
  · rw [loc]
    exact C.combine u _ h.service j i ⟨req.2.1,req.1,req.2.2.symm⟩ loc.symm

theorem Fits.unite (h : Fits C u s) (req : u.Request i j) (loc : C.level i = C.level j) :
    let z := Colors.unite q (s,C.level i,i.val,j.val)
    Fits C (u.balance i j) z.1 ∧
    z.2 + potential C (u.balance i j) z.1 ≤ potential C u s + (C.price+22) := by
  obtain ⟨valid,cost⟩ := h.oriented req loc
  obtain ⟨labels,ok,spent⟩ := h.roster.balance req.2.2
  simp only [Colors.unite,Cost.bind,frame,labels,spent]
  refine ⟨⟨ok,valid,h.levels loc⟩,?_⟩
  have a := u.balance_labels req.2.2
  have b := Nat.mul_le_mul_left (C.price+9) (Finset.card_le_card (u.balance_pending req))
  dsimp only [potential,reserve]
  omega

end GMP.Panels.Colors
