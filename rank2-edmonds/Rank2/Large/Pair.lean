import Rank2.Large.Order
import Rank2.Large.SetOps
import Rank2.Large.Profiles

/-! Selecting a pair of colour counts from the table by a scan.
The intersection and two complementary masks are obtained by entrywise
Boolean operations. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Assemble
open Flow Finset Run
variable {E K : Type} [Field K] [DecidableEq K] [DecidableEq E] [Fintype E] [Online.Address E]
  {q i : ℕ} {S : Finset E} {W : Wire} {P : Profile E} {G : Ground E}

def pairTest (P : Profile E) (q : ℕ) (i : Fin (q^2)) : Code W Flag :=
  .le (PutMask.differenceSize (sampleAt P q i) (sampleAt P q (i+1)))
    (.number (widthLimit q))

theorem pairTest_spec (h : K → ℕ) (u : W K) (P : Profile E) (q : ℕ) (i : Fin (q^2)) :
    Tests (pairTest P q i) h u ((sampleAt P q i \ smaller P q i).card ≤ widthLimit q)
      (Fintype.card E*23+3) 0 := by
  have hc := PutMask.differenceSize_ok (sampleAt P q i) (sampleAt P q (i+1)) h u
  have he : sampleAt P q i \ sampleAt P q (i+1) =
      sampleAt P q i \ smaller P q i := by
    ext x; simp [smaller]
  rw [he] at hc
  exact Tests.le hc (Paint.number_spec h u _)

def selectPair (P : Profile E) (q : ℕ) : Flow W W ℕ :=
  (scanAll (pairTest P q)).map (fun r => r.elim 0 (fun a => a.val))

def selectCost (q e : ℕ) := q^2*(e*23+4)

theorem selectPair_spec (h : K → ℕ) (u : W K) (hp : Complete G S q (colours q) P)
    (hq : 0 < q) (he : S.card ≤ 2*q^400) :
    ∃ i < q^2, (sampleAt P q i \ smaller P q i).card ≤ widthLimit q ∧
      Holds (selectPair P q) h u u i (selectCost q (Fintype.card E)) 0 := by
  obtain ⟨r,hr,hw⟩ := scanAll_spec (pairTest_spec h u P q)
  rw [Fintype.card_fin] at hw
  cases r with
  | none =>
    obtain ⟨i,hi,hb⟩ := hp.sparse hq he
    exact (hr ⟨i,hi⟩ hb).elim
  | some i => exact ⟨i.val,i.isLt,hr,hw.map _⟩

abbrev PiecesOf (E : Type) := Finset E × Finset E × Finset E

def fields (P : Profile E) (q i : ℕ) (S : Finset E) : Flow W W (PiecesOf E) :=
  let B := sampleAt P q i
  let U := sampleAt P q (i+1)
  (PutMask.intersect B U).bind fun A =>
    ((PutMask.difference B A).map List.toFinset).bind fun T =>
      ((PutMask.difference S B).map List.toFinset).map (A,T,·)

def fieldCost (e : ℕ) := e*20 + (e*22 + e*22)

theorem fields_spec (h : K → ℕ) (u : W K) (P : Profile E) (q i : ℕ) (S : Finset E) :
    let B := sampleAt P q i
    let A := smaller P q i
    Holds (fields P q i S) h u u (A,B \ A,S \ B) (fieldCost (Fintype.card E)) 0 := by
  intro B A
  have hx := PutMask.intersect_ok B (sampleAt P q (i+1)) h u
  have hy := (PutMask.difference_ok B A h u).map List.toFinset
  have hz := (PutMask.difference_ok S B h u).map List.toFinset
  rw [orderedPart_finset] at hy hz
  exact hx.bind (f := fun X => ((PutMask.difference B X).map List.toFinset).bind fun T =>
    ((PutMask.difference S B).map List.toFinset).map (X,T,·))
    (hy.bind (f := fun T => ((PutMask.difference S B).map List.toFinset).map (A,T,·))
      (hz.map (A,B \ A,·)))

end Rank2.Large.Assemble
