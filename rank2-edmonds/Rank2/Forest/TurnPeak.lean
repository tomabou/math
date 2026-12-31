import Rank2.Forest.TurnUpdate
import Rank2.Forest.AllowancePeak

/-! A uniform polynomial for the whole sequence of complementary
updates. Normalization bounds never feed back into the raw entries. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Circuit Polynomial

variable {α : Type} {L n j t h : α → ℕ}

theorem pNormal (hn : Poly L n) (hh : Poly L h) :
    Poly L (fun i => normalH (n i) (h i)) :=
  (hn.inverse hh).add (hn.times (hn.inverse hh) hh)

theorem pProd (hn : Poly L n) (hh : Poly L h) :
    Poly L (fun i => prodH (n i) (h i)) :=
  (hn.mul (((Poly.const L 2).mul hh).add (Poly.const L 5))).add (Poly.const L 2)

theorem pStep (hn : Poly L n) (hh : Poly L h) :
    Poly L (fun i => stepH (n i) (h i)) := by
  have s := Poly.const L 2
  have a := ((pProd hn hh).add (s.mul hh)).add (Poly.const L 5)
  have b := (hn.mul ((s.mul a).add (Poly.const L 5))).add (Poly.const L 11)
  exact ((s.mul a).add (s.mul b)).add (Poly.const L 7)

theorem pExchange (hn : Poly L n) (hh : Poly L h) :
    Poly L (fun i => exchangeH (n i) (h i)) :=
  pStep hn (((Poly.const L 2).mul hh).add (Poly.const L 3))

theorem pFirst (hn : Poly L n) (hh : Poly L h) :
    Poly L (fun i => firstH (n i) (h i)) := by
  have s := Poly.const L 2
  have a := (hn.mul ((s.mul (hh.add (pProd hn hh))).add (Poly.const L 5))).add
    (Poly.const L 7)
  have b := (hh.add (hn.mul ((s.mul hh).add (Poly.const L 5)))).add (Poly.const L 4)
  have c := pExchange hn (pStep hn ((s.mul hh).add (Poly.const L 7)))
  exact ((a.add b).add c).add (pStep hn hh)

theorem pUpdate (hn : Poly L n) (hh : Poly L h) :
    Poly L (fun i => updateH (n i) (h i)) :=
  pExchange hn (pExchange hn (pFirst hn hh))

theorem pCycle (hn : Poly L n) (hj : Poly L j) (hh : Poly L h) :
    Poly L (fun i => cycleH (n i) (j i) (h i)) := by
  have d := (hh.add (pNormal (hn.add hj) hh)).add (Poly.const L 2)
  exact pmax (pUpdate hn d) ((d.add ((d.add d).add (Poly.const L 2))).add (Poly.const L 3))

theorem pTurn (hn : Poly L n) (hj : Poly L j) (ht : Poly L t) (hh : Poly L h) :
    Poly L (fun i => Space.Turn.high (n i) (j i) (t i) (h i)) := by
  have s := hh.add (Poly.const L 5)
  have r := s.add (ht.mul (((Poly.const L 2).mul s).add (Poly.const L 5)))
  exact pmax s (pmax s (pCycle hn hj r))

theorem turn_poly :
    ∃ P : ℕ[X], ∀ n j t h, Space.Turn.high n j t h ≤ P.eval (n+j+t+h) := by
  let L := fun i : ℕ × ℕ × ℕ × ℕ => i.1+i.2.1+i.2.2.1+i.2.2.2
  have hn : Poly L (fun i => i.1) := Poly.basic (by intro i; unfold L; omega)
  have hj : Poly L (fun i => i.2.1) := Poly.basic (by intro i; unfold L; omega)
  have ht : Poly L (fun i => i.2.2.1) := Poly.basic (by intro i; unfold L; omega)
  have hh : Poly L (fun i => i.2.2.2) := Poly.basic (by intro i; unfold L; omega)
  obtain ⟨P,hP⟩ := pTurn hn hj ht hh
  exact ⟨P,fun n j t h => hP (n,j,t,h)⟩

end Rank2.Forest.Frame.Program
