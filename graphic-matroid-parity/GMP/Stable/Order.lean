import GMP.Stable.Loops

namespace GMP.Reduction.ArrayCode.Exact

open Cost

variable {n m : ℕ} (G : Instance (Fin n) (Fin m))

theorem choice_price {X : Type} (b : Run Bool) (p q : Unit → Run X) {c : ℕ}
    (hp : (p ()).2 = c) (hq : (q ()).2 = c) :
    (branch b p q).2 = b.2+c+1 := by
  unfold branch
  cases b.1 <;> simp [hp,hq]

/-- Sorting an edge or exchanging the two edges of a pair changes
the value only. Both arms take the same number of operations. -/
theorem key_price (a : Array ℕ) (i : ℕ) : (readKey a i).2 = 29 := by
  have e (x : Edge) : (oriented x).2 = 2 :=
    choice_price _ _ _ (c := 0) rfl rfl
  have f (x y : Edge) : (inOrder x y).2 = 3 :=
    choice_price _ _ _ (c := 1) rfl rfl
  have k (x y : Edge) :
      (branch (inOrder x y) (fun _ => ret (x,y)) (fun _ => ret (y,x))).2 = 4 := by
    rw [choice_price _ _ _ (c := 0) rfl rfl,f]
  simp only [readKey,ordered,Cost.bind,e,k]
  rfl

theorem digit_price (f : Pair → ℕ) (a : Array ℕ) (i : ℕ) : (digit f a i).2 = 30 := by
  simp only [digit,Cost.bind,key_price]
  rfl

theorem price_pass {d : Digit} (hc : ∀ i, (d i).2 = 30) (n : ℕ) (a : Array ℕ) :
    (pass d a n).2 = 15 + 11*n + 86*a.size := by
  have count (i : ℕ) (s : Array ℕ) : (bump d a i s).2 = 38 := by
    simp only [bump_eq,hc]
  have scan (i : ℕ) (s : Array ℕ × ℕ) : (prefixStep i s).2 = 6 := rfl
  have move (i : ℕ) (s : Cells) : (place d a i s).2 = 41 := by
    simp only [place_eq,hc]
  simp only [pass,histogram,scatter,prefixScan,Cost.bind,alloc,size,ret]
  rw [flat _ _ _ _ count,flat _ _ _ _ scan,flat _ _ _ _ move]
  omega

theorem reorder_price (f : Pair → ℕ) (a : Array ℕ) :
    (reorder f (encode G) a).2 = 15 + 11*n + 86*a.size :=
  price_pass (digit_price f _) n _

theorem reorder_size (f : Pair → ℕ) (x : Input) (a : Array ℕ) :
    (reorder f x a).1.size = a.size := by
  have preserves (d : Digit) (t : Array ℕ) (i : ℕ) :
      (Cost.loop i (place d a) (t,Array.replicate a.size 0)).1.2.size = a.size := by
    induction i with
    | zero => exact Array.size_replicate
    | succ i ih =>
      rw [loop_succ]
      simp only [place_eq,Array.size_setIfInBounds,ih]
  simp only [reorder,pass,scatter,Cost.bind,ret,size,alloc]
  exact preserves _ _ _

theorem initial_price :
    (identityArray (encode G).2).2 = 7 + 7*m := by
  simp only [identityArray,numPairs_encode,Cost.bind]
  rw [tab_cost _ _ 0 (fun _ => rfl)]
  omega

/-- Four stable passes have the same cost independently of all
endpoint values, including invalid labels and repeated occurrences. -/
theorem order_price :
    (order (encode G)).2 = 71 + 44*n + 351*m := by
  have seed : (identityArray (encode G).2).1.size = m := by
    rw [← Array.length_toList,(identity_spec G).1,List.length_map,List.length_finRange]
  simp only [order,four,Cost.bind,initial_price,reorder_price,reorder_size,seed]
  omega

end GMP.Reduction.ArrayCode.Exact
