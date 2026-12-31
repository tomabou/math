import NR53.ReelBasic

/-! Copying a prefix visits only the requested number of cells. This also handles a longer second list in a sparse minor test. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Reel
open Finset
variable {V X Y F Z : Type} [Field F] [DecidableEq F]
    {I : Type*} {T : I → ℝ}
    {x : X} {e : V → X} {u v : List V} {p : V}

def clip (x : X) (k : ℕ) (b : Data X) : Data X :=
  let n := min k b.1
  (n,tab x n (fun i => read b (n-1-i)))

theorem clip_eq (k : ℕ) :
    clip x k (image x e u) = image x e (u.take k) := by
  have a : (u.take k).length = min k u.length := List.length_take
  apply Prod.ext
  · exact a.symm
  funext i
  simp only [clip,length,← a]
  by_cases g : i < (u.take k).length
  · have m : (u.take k).length-1-i < u.length := by rw [a] at *;omega
    have r : i < (u.take k).reverse.length := by rwa [List.length_reverse]
    rw [tab_in _ _ g,read_at m,reverse_at r,List.getElem_reverse,List.getElem_take]
  · rw [tab_out _ _ (Nat.le_of_not_lt g)]
    simp only [image,List.getElem?_eq_none (show (u.take k).reverse.length ≤ i by
      rw [List.length_reverse];omega)]
    rfl

theorem paid_clip (x : I → X) (k : I → ℕ) (a : I → Data X)
    (h : Budget T) (cap : ∀ i, (k i:ℝ) ≤ T i) :
    Paid F (fun i => (x i,k i,a i)) (fun i => clip (x i) (k i) (a i)) T := by
  let B := X × ℕ × Data X
  have m : Fixed F (fun y : B => min y.2.1 y.2.2.1) := by
    let z := Fixed.var (F := F) (X := B)
    exact ((z.snd.fst.lt z.snd.snd.fst).by_test z.snd.fst z.snd.snd.fst).congr
      (fun _ => by split <;> omega)
  let v := Fixed.var (F := F) (X := B × ℕ)
  have p := fixed_read v.fst.snd.snd (((v.fst.seq m).dec (.num 1)).dec v.snd)
  exact (m.paid _ h).pair (m.payTab Fixed.var.fst p _ h
    (fun i => (Nat.cast_le.mpr (min_le_left _ _)).trans (cap i)))

end NR53.Reel
