import NR53.Budget
import NR53.FastProduct

/-! One block of the horizontal tiling of a product. -/
set_option autoImplicit false
namespace NR53
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {s : ℝ}
    {shape : ℕ → ℕ → Prop}

def strip (x : Job F) (l : ℕ) : Job F :=
  (x.1,x.2.1,rectangle x.1.2 x.1.1 (fun i j => x.2.2 i (j+x.1.1*l)))

def productTile (x : Job F) (l : ℕ) : Grid F :=
  rectangle x.1.1 x.1.1 (fun i j => dot x.2.1 x.2.2 x.1.2 i (j+x.1.1*l))

omit [DecidableEq F] in
theorem strip_law (x : Job F) (l i j : ℕ) (hj : j < x.1.1) :
    dot (strip x l).2.1 (strip x l).2.2 x.1.2 i j =
      dot x.2.1 x.2.2 x.1.2 i (j+x.1.1*l) := by
  apply Finset.sum_congr rfl
  intro k _
  simp only [strip,rectangle_in _ k.isLt hj]

omit [DecidableEq F] in
theorem rectangle_congr {n m : ℕ} {A B : Grid F}
    (eq : ∀ i j, i < n → j < m → A i j = B i j) :
    rectangle n m A = rectangle n m B := by
  funext i j
  by_cases hi : i < n
  · by_cases hj : j < m
    · simp [hi,hj,eq i j hi hj]
    · simp [rectangle,tab,hi,hj]
  · simp [rectangle,tab,hi]

theorem ProductSpec.blocks (P : ProductSpec F s shape) (hs : 2 ≤ s)
    (x : I → Job F) (l : I → ℕ)
    (hn : ∀ i, 0 < (x i).1.1) (hb : ∀ i, (x i).1.2 ≤ (x i).1.1)
    (hx : ∀ i, shape (x i).1.1 (x i).1.2) :
    Paid F (fun i => (x i,l i)) (fun i => productTile (x i) (l i))
      (fun i => ((x i).1.1:ℝ)^s) := by
  let T := fun i => ((x i).1.1:ℝ)^s
  have ht : Budget T := (Budget.of_nat hn).pow (by linarith)
  let a := fun i => (x i,l i)
  have z := Fixed.var (F := F) (X := Job F × ℕ)
  have u := Fixed.var (F := F) (X := ((Job F × ℕ) × ℕ) × ℕ)
  have y := u.fst.fst
  have g := (y.fst.snd.snd.get u.fst.snd).get (u.snd.inc (y.fst.fst.fst.times y.snd))
  have copy := Fixed.payRect z.fst.fst.snd z.fst.fst.fst g a ht (fun i =>
    box_le (hn i) (hn i) (hb i) le_rfl (pow_cover (hn i) hs))
  have b := Paid.input (F := F) (a := a) (T := T)
  have prep : Paid F a (fun i => strip (x i) (l i)) T :=
    b.fst.fst.pair (b.fst.snd.fst.pair copy)
  obtain ⟨code,C,_,run⟩ := P
  let out := fun i => (code.run (strip (x i) (l i))).1
  have exec : Paid F (fun i => strip (x i) (l i)) out T :=
    ⟨code,C,fun i => ⟨rfl,(run (strip (x i) (l i)) (hn i) (hx i)).2⟩⟩
  have v := Fixed.var (F := F) (X := ℕ × Grid F)
  have t := Fixed.var (F := F) (X := ((ℕ × Grid F) × ℕ) × ℕ)
  have result := Fixed.payRect v.fst v.fst ((t.fst.fst.snd.get t.fst.snd).get t.snd)
    (fun i => ((x i).1.1,out i)) ht
    (fun i => box_le (hn i) (hn i) le_rfl le_rfl (pow_cover (hn i) hs))
  apply ((b.fst.fst.fst.pair (prep.seq exec)).seq result).congr
  intro i
  apply rectangle_congr
  intro j k hj hk
  exact ((run (strip (x i) (l i)) (hn i) (hx i)).1 j k hj hk).trans
    (strip_law _ _ _ _ hk)

end NR53
