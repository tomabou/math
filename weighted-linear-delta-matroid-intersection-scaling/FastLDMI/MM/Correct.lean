import FastLDMI.MM.Algebra

/-!
Correctness of the materialized inputs of a node, the child table and its
recombination, followed by zero extension and restriction to the input shape.
-/

namespace FastLDMI.MM
open Finset

variable {F A : Type} [CommRing F] {m n k a b c r h u v : ℕ}

/-- A fixed pair of high digits leaves one complete low-digit block. -/
def window (X : Mat F (a^(h+1)) (b^(h+1))) (i : Fin (a^h)) (j : Fin (b^h)) :
    Mat F a b :=
  fun p q => X (join (i,p)) (join (j,q))

def mix (w : Mat F a b) (X : Mat F (a^(h+1)) (b^(h+1))) : Mat F (a^h) (b^h) :=
  fun i j => dot w (window X i j)

def resizeSpec (X : Mat F m n) (u v : ℕ) : Mat F u v :=
  fun i j => if hi : i.val < m then
    if hj : j.val < n then X ⟨i.val,hi⟩ ⟨j.val,hj⟩ else 0 else 0

theorem resized_product {p q t : ℕ} (hm : m ≤ p) (hn : n ≤ q) (hk : k ≤ t)
    (X : Mat F m k) (Y : Mat F k n) :
    resizeSpec (product (resizeSpec X p t) (resizeSpec Y t q)) m n = product X Y := by
  funext i j
  have hi := i.isLt.trans_le hm
  have hj := j.isLt.trans_le hn
  rw [resizeSpec, dif_pos hi, dif_pos hj, product, product]
  symm
  refine Fintype.sum_of_injective (Fin.castLE hk) (Fin.castLE_injective hk) _ _ ?_ ?_
  · intro l hl
    have hl' : ¬l.val < k := fun h => hl ⟨⟨l.val,h⟩, rfl⟩
    simp [resizeSpec, hl']
  · intro l
    simp [resizeSpec]

namespace Program

theorem form_val (d : Program F A (Bound (a^h))) (e : Program F A (Bound (b^h)))
    (w : Program F A (Tensor F r a b)) (x : Program F A (Mat F (a^(h+1)) (b^(h+1))))
    (t : Program F A (Fin r)) (s : A) :
    (form d e w x t).val s = mix (w.val s (t.val s)) (x.val s) := by
  funext i j
  simp only [form, tab2, sum2, cell, coef, mul, tab, sum, get, pair, pipe, up, fst, snd,
    digit, total_eq, mix, dot, window]

theorem prepare_val (s : Stack a b c (h+1)) (w : Tables F a b c r)
    (X : Mat F (a^(h+1)) (c^(h+1))) (Y : Mat F (c^(h+1)) (b^(h+1))) (t : Fin r) :
    (prepare a b c r h).val ((s,w,X,Y),t) =
      (s.parent,w,mix (w.1 t) X,mix (w.2.1 t) Y) := by
  simp only [prepare, pair, form_val, prev, left, right, pipe, fst, snd]

theorem collect_val (s : Stack a b c (h+1)) (w : Tensor F r a b)
    (z : Tensor F r (a^h) (b^h)) (i : Fin (a^(h+1))) (j : Fin (b^(h+1))) :
    (collect a b c r h).val (s,w,z) i j =
      ∑ t, z t (high i) (high j) * w t (low i) (low j) := by
  simp only [collect, tab2, cell, coef, mul, tab, sum, get, pair, pipe, up, fst, snd, arg,
    left, right, lo, hi, total_eq, id]

theorem leaf_val (s : Stack a b c 0) (w : Tables F a b c r)
    (X : Mat F (a^0) (c^0)) (Y : Mat F (c^0) (b^0)) :
    (leaf a b c r).val (s,w,X,Y) = product X Y := by
  funext i j
  letI : Unique (Fin (c^0)) := (inferInstance : Unique (Fin 1))
  rw [product, Fintype.sum_unique]
  cases s
  rfl

theorem power_val (w : Tables F a b c r) (hw : Identity w) (s : Stack a b c h)
    (X : Mat F (a^h) (c^h)) (Y : Mat F (c^h) (b^h)) :
    (power a b c r h).val (s,w,X,Y) = product X Y := by
  induction h with
  | zero => exact leaf_val s w X Y
  | succ h ih =>
    funext i j
    rw [power]
    change (collect a b c r h).val (s,w.2.2,fun t =>
      (power a b c r h).val ((prepare a b c r h).val ((s,w,X,Y),t))) i j = _
    rw [collect_val]
    simp only [prepare_val, ih, product, sum_mul]
    rw [sum_comm, ← (digits c h).sum_comp, sum_pairs]
    apply sum_congr rfl
    intro l _
    have e := hw.cell (window X (high i) l) (window Y l (high j)) (low i) (low j)
    simpa only [mix, window, join_high_low, digits, Equiv.coe_fn_mk] using e

theorem resize_val (d : Program F A (Bound u)) (e : Program F A (Bound v))
    (x : Program F A (Mat F m n)) (z : A) :
    (resize d e x).val z = resizeSpec (x.val z) u v := by
  funext i j
  simp only [resize, tab2, tab, pair, pipe, up, safe, left, right, fst, snd, arg, zero, id,
    clipped, resizeSpec]
  split <;> split <;> rfl

theorem padded_val (w : Tables ℤ a b c r) (s : Stack a b c h)
    (X : Mat F m k) (Y : Mat F k n) :
    (padded w m n k h).val (s,X,Y) =
      (s,liftTables F w,resizeSpec X (a^h) (c^h),resizeSpec Y (c^h) (b^h)) := by
  simp only [padded, pair, load_val, resize_val, left, right, pipe, fst, snd]

theorem full_val (w : Tables ℤ a b c r) (hw : Identity w) (s : Stack a b c h)
    (X : Mat F m k) (Y : Mat F k n) (hm : m ≤ a^h) (hn : n ≤ b^h) (hk : k ≤ c^h) :
    (full w m n k h).val (s,X,Y) = product X Y := by
  simp only [full, pipe, resize_val, arg, id, padded_val, power_val _ (Identity.lift hw)]
  exact resized_product hm hn hk X Y

end Program

theorem Seed.value_eq (s : Seed) (hs : Identity s.tables)
    (N : ℕ) (X : Mat F m k) (Y : Mat F k n) :
    let h := (Dimensions.build s.a s.b s.c s.base s.base_ge N).value.height
    m ≤ s.a^h → n ≤ s.b^h → k ≤ s.c^h → (s.run N X Y).value = product X Y := by
  intro h hm hn hk
  rw [Seed.run_eq]
  exact Program.full_val _ hs _ X Y hm hn hk

end FastLDMI.MM
