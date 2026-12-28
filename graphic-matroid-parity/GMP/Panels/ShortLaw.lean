import GMP.Panels.Mission

/-!
# The local obligations of a short-length implementation

An unresolved report says that the row and cut really have the stated
false contact in the current auxiliary pairing. Searches preserve the
report. Only a justified repair changes that pairing. There is one
repair allowance per row, so these allowances also bound the number
of restarts independently of the cost analysis.
-/

namespace GMP.Panels.Short

open GMP.Cost Colors Dispatch Stack

variable {S : Type} {n : ℕ} {B : Board (Fin n)} {q : Directory S}

structure Protocol (L : Guide B) (C : Catalog q n) (H : Tools S) (I : Inspect S) where
  levels : C.level = B.level
  spare : S → ℕ
  unresolved : S → Issue → Prop
  unit : ℕ
  initial : ∀ u s, C.valid u s → spare s ≤ n
  discard : ∀ u s, C.valid u s → ∀ i, u.keep i = true →
    spare (q.erase.run (s,C.level i,i.val)).1 ≤ spare s
  unite : ∀ u s, C.valid u s → ∀ i j, u.Request i j → C.level i = C.level j →
    spare (q.merge.run (s,C.level i,(u.tint j).val,(u.tint i).val)).1 ≤ spare s
  inspect : ∀ u s, C.valid u s → B.Accurate u → ∀ i j, Ready L u i j → 0 < B.level i →
    let z := I.run (s,keys B i j)
    C.valid u z.1.1 ∧ Plan L u i j z.1.2 ∧
    (∀ t, unresolved s t → unresolved z.1.1 t) ∧
    (4 < z.1.2.1.1 → unresolved z.1.1 z.1.2.2) ∧
    spare z.1.1 ≤ spare s ∧ z.2 + C.credit u z.1.1 ≤ C.credit u s + unit
  repair : ∀ u s, C.valid u s → ∀ t, unresolved s t → L.justified t →
    let z := H.repair.run (s,t)
    C.valid u z.1 ∧ spare z.1 < spare s ∧
    z.2 + C.credit u z.1 + (C.price+80) ≤ C.credit u s

namespace Protocol

variable {L : Guide B} {C : Catalog q n} {H : Tools S} {I : Inspect S}
  (P : Protocol L C H I)
  {u : Front (Fin n)} {i j : Fin n} {s : Desk S} {z : Alert}

def rank (u : Front (Fin n)) (s : Desk S) := u.mass + P.spare s.1

theorem rank_le (fit : Fits C u s) : P.rank u s ≤ 3*n := by
  have a := u.mass_le
  rw [Fintype.card_fin] at a
  have b := P.initial _ _ fit.service
  unfold rank
  omega

theorem spare_unite (fit : Fits C u s) (req : u.Request i j) (loc : C.level i = C.level j) :
    P.spare (Colors.unite q (s,C.level i,i.val,j.val)).1.1 ≤ P.spare s.1 := by
  have eq := (fit.roster.balance req.2.2).1
  simp only [Colors.unite,bind_val,frame,eq]
  rcases u.oriented i j with e|e <;> rw [e]
  · exact P.unite _ _ fit.service _ _ req loc
  · rw [loc]
    exact P.unite _ _ fit.service _ _ req.reverse loc.symm

theorem stale (m : Bool × Issue) (x y : S) (z : Alert)
    (carry : ∀ t, P.unresolved x t → P.unresolved y t)
    (new : 4 < z.1.1 → P.unresolved y z.2)
    (active : m.1 = false → P.unresolved x m.2)
    (go : 4 ≤ z.1.1) :
    (taskAfter m z).1 = false → P.unresolved y (taskAfter m z).2 := by
  unfold taskAfter
  split
  · exact fun f => carry _ (active f)
  · exact fun _ => new (by omega)

end Protocol
end GMP.Panels.Short
