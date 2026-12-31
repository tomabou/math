import Rank2.UniformGrid.Search
import Rank2.UniformElim.Execute
import Rank2.GridCode

/-! From the factored input to an ordinary rectangular matrix. Each
index is decoded by at most two interval tests and subtractions; the
two copies of the variable indices occupy contiguous intervals. -/
set_option autoImplicit false
namespace Rank2.UniformGrid
open Grid UniformMM
open UniformDense (Post Same tick pass fill fillW fill_ok fill_same)
variable {m n p b : ℕ} {K : Type} [Field K] {a : Data n p m K} {g : Gauge K}

abbrev widthAt (n m : ℕ) := n+(m+m)

def lane (m : ℕ) : Line m ≃ (Fin m ⊕ Fin m) where
  toFun := fun i => if i.2 = 0 then .inl i.1 else .inr i.1
  invFun := Sum.elim (fun i => (i,0)) (fun i => (i,1))
  left_inv := by rintro ⟨i,k⟩; fin_cases k <;> rfl
  right_inv := by rintro (i|i) <;> simp

def locate (n m : ℕ) : Side n m ≃ Fin (widthAt n m) :=
  (Equiv.sumCongr (Equiv.refl _) ((lane m).trans finSumFinEquiv)).trans finSumFinEquiv

abbrev Tile (K : Type) (n p m : ℕ) := Array2 K (widthAt n m) (widthAt p m)

/-- A block read, paying even when a test short-circuits. All four
possibilities use at most three tag or coordinate comparisons and one
three-index input read. The arithmetic in the bottom left is a single
subtraction from the literal zero. -/
def cell (f : K → ℕ) (a : Data n p m K) (x : Tags m) :
    Side n m → Side p m → Run K
  | .inl i, .inl j =>
    let z := a.1 i j
    .step z 16 (f z)
  | .inr i, .inl j =>
    let z := a.2.2 i.1 i.2 j
    let y := 0-z
    .step y 24 (max (f z) (max (f 0) (f y)))
  | .inl i, .inr j =>
    let z := if x.get j.1 = 0 then 0 else a.2.1 j.1 i j.2
    .step z 30 (f z)
  | .inr i, .inr j =>
    let z : K := if i=j ∧ x.get j.1 ≠ 2 then 1 else 0
    .step z 30 (f z)

theorem cell_ok (ha : Pencil.InputBound g b a) (x : Tags m)
    (i : Side n m) (j : Side p m) :
    Post (cell (height g) a x i j) 30 (b+5)
      (fun z => z=readout a x.get i j ∧ height g z ≤ b+5) := by
  have hz := height_zero g
  have ho := height_one g
  rcases i with i | i <;> rcases j with j | j
  · have h := ha.1 i j
    exact ⟨⟨rfl,h.trans (by omega)⟩,show 16 ≤ 30 by decide,h.trans (by omega)⟩
  · have h : height g (a.2.1 j.1 i j.2) ≤ b := ha.2.1 i j
    by_cases he : x.get j.1 = 0 <;>
      refine ⟨⟨?_,?_⟩,le_rfl,?_⟩ <;>
      simp [cell,readout,block,second,he,Run.step] <;> omega
  · have h : height g (a.2.2 i.1 i.2 j) ≤ b := ha.2.2 i j
    have hh := height_sub hz h
    refine ⟨⟨by simp [cell,Run.step,readout,block],?_⟩,show 24 ≤ 30 by decide,?_⟩
    · dsimp [cell,Run.step]; omega
    dsimp [cell,Run.step]; omega
  · let z : K := if i=j ∧ x.get j.1 ≠ 2 then 1 else 0
    have h : height g z ≤ b+5 := by unfold z; split <;> omega
    have e : z = readout a x.get (.inr i) (.inr j) := by
      by_cases he : i=j <;> by_cases ht : x.get j.1 = 2 <;>
        simp [z,readout,block,first,he,ht]
    exact ⟨⟨e,h⟩,le_rfl,h⟩

theorem cell_same (a : Data n p m K) (x : Tags m)
    (i : Side n m) (j : Side p m) (f h : K → ℕ) :
    Same (cell f a x i j) (cell h a x i j) := by
  cases i <;> cases j <;> exact ⟨rfl,rfl⟩

def entry (f : K → ℕ) (a : Data n p m K) (x : Tags m)
    (i : Fin (widthAt n m)) (j : Fin (widthAt p m)) : Run K :=
  tick 36 <| cell f a x ((locate n m).symm i) ((locate p m).symm j)

def assemble (f : K → ℕ) (a : Data n p m K) (x : Tags m) : Run (Tile K n p m) :=
  tick 16 <| fill fun i => fill fun j => entry f a x i j

def price (n p m : ℕ) := 16 + fillW (widthAt n m) (fillW (widthAt p m) 66)

theorem assemble_same (a : Data n p m K) (x : Tags m) (f h : K → ℕ) :
    Same (assemble f a x) (assemble h a x) :=
  (fill_same fun _ => fill_same fun _ => (cell_same _ _ _ _ _ _).tick _).tick _

theorem assemble_ok (ha : Pencil.InputBound g b a) (x : Tags m) :
    Post (assemble (height g) a x) (price n p m) (b+5)
      (fun M => Small g (b+5) (graph M) ∧ (graph M).rank = score a x.get) := by
  let e := (locate n m).symm
  let d := (locate p m).symm
  let Q (i : Fin (widthAt n m)) (j : Fin (widthAt p m)) (z : K) :=
    z = readout a x.get (e i) (d j) ∧ height g z ≤ b+5
  have h (i j) : Post (entry (height g) a x i j) 66 (b+5) (Q i j) :=
    (cell_ok ha x (e i) (d j)).tick _
  have hr (i) : Post (fill (entry (height g) a x i)) (fillW (widthAt p m) 66)
      (b+5) (fun v => ∀ j, Q i j (v.get j)) := fill_ok (h i)
  apply Post.tick
  apply (fill_ok hr).imp
  intro M hM
  have he : graph M = (readout a x.get).submatrix e d :=
    Matrix.ext (fun i j => (hM i j).1)
  exact ⟨fun i j => (hM i j).2, by rw [he,Matrix.rank_submatrix]; rfl⟩

end Rank2.UniformGrid
