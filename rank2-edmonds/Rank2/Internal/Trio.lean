import Rank2.Internal.Bridge

/-! A single-coordinate transition from sparse success to sparse
failure yields a scalar obstruction on at most three blocks. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Pencil Transfer
open Forest (Tree Live orient)
variable {m : ℕ} {K : Type} [Field K] {s d : Support m}
    {a : Left m K} {b : Right m K} {C S : Mid m K} {T : Tree s}
    {r i j : Fin m} {z : K} {t : Fin m → K}

def trio (r i j : Fin m) : Support m := fun k => decide (k = r ∨ k = i ∨ k = j)

theorem mem_trio {k : Fin m} : trio r i j k = true ↔ k = r ∨ k = i ∨ k = j := by simp [trio]

theorem trio_le (hr : s r = true) (hi : s i = true) (hj : s j = true) : trio r i j ≤ s := by
  intro k
  rw [Bool.le_iff_imp,mem_trio]
  rintro (rfl | rfl | rfl) <;> assumption

theorem trio_rotate (r i j : Fin m) : trio i j r = trio r i j := by
  funext k
  simp [trio,or_left_comm,or_comm]

theorem trio_swap (r i j : Fin m) : trio r j i = trio r i j := by
  funext k
  simp [trio,or_comm]

theorem trio_one (r i j : Fin m) : trio r i j r = true := by simp [trio]
theorem trio_two (r i j : Fin m) : trio r i j i = true := by simp [trio]
theorem trio_three (r i j : Fin m) : trio r i j j = true := by simp [trio]

theorem given_vanishes (h : Safe T C b) (hf : T.Fits a C b) (hd : d ≤ s)
    (hv : Vanishes (T.predicted C b) C b d t) :
    Vanishes a C b d t := by
  obtain ⟨v,hv'⟩ := h.edges.predict_of_fits h.live hf
  rw [Vanishes,← scales_disp] at hv ⊢
  let f := liftHom m K
  have hr := of_regular (disp_regular C d t)
  have hs := On.solve hr ((disp_supported d t).mono hd) (b.map f)
  rw [Matrix.mul_assoc] at hv ⊢
  apply Matrix.ext
  intro p q
  cases p; cases q
  let w := (res (C.map f) (scales (disp d t)) * b.map f)
  have e : (a.map f * w) () () = f v * ((T.predicted C b).map f * w) () () := by
    rw [row_col_sum,row_col_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : s i
    · have he : col w i = 0 := hs i hi
      simp [he]
    · have he : row (a.map f) i = f v • row ((T.predicted C b).map f) i := by
        rw [row_map,row_map,hv' i hi]
        ext l m
        simp
      rw [he,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  unfold w f at e
  rw [hv,Matrix.zero_apply,mul_zero] at e
  exact e

theorem scalar_failure (h : Safe T C b) (hf : T.Fits a C b)
    (hi : s r = true) (hr : Resolves C (scales (spike r z)) S) (he : a*S*b ≠ 0)
    (t : Fin m → K) : ¬Vanishes (T.predicted C b) C b (trio r r r) t := by
  intro hv
  exact he ((given_vanishes h hf (trio_le hi hi hi) hv).atPoint _ (spike_supported (trio_one ..) z) hr)

theorem point_failure (h : Safe T C b) (hf : T.Fits a C b)
    (hi : s r = true) (hj : s i = true)
    (hr : Resolves C (scales (spike r z)) S)
    (he : direct (moveL C S a) (moveR C S b) i ≠ 0)
    (t : Fin m → K) : ¬Vanishes (T.predicted C b) C b (trio r i i) t := by
  intro hv
  have h0 := given_vanishes h hf (trio_le hi hj hj) hv
  have h1 := h0.shift le_rfl (spike_supported (trio_one ..) _) hr t
  exact he (h1.single (trio_two ..)).first

theorem edge_failure (h : Safe T C b) (hf : T.Fits a C b)
    (hi : s r = true) (hj : s i = true) (hk : s j = true)
    (hr : Resolves C (scales (spike r z)) S)
    (he : mixed (moveL C S a) (advance C S) (moveR C S b) i j ≠ 0)
    (t : Fin m → K) : ¬Vanishes (T.predicted C b) C b (trio r i j) t := by
  intro hv
  have h0 := given_vanishes h hf (trio_le hi hj hk) hv
  have h1 := h0.shift le_rfl (spike_supported (trio_one ..) _) hr t
  exact he (h1.mixed (trio_two ..) (trio_three ..))

theorem obstruction (h : Safe T C b) (hf : T.Fits a C b)
    (hi : s r = true) (hr : Resolves C (scales (spike r z)) S)
    (he : a*S*b ≠ 0 ∨ ¬T.Fits (moveL C S a) (advance C S) (moveR C S b))
    (t : Fin m → K) :
    ∃ i j, s i = true ∧ s j = true ∧ ¬Vanishes (T.predicted C b) C b (trio r i j) t := by
  rcases he with he | he
  · exact ⟨r,r,hi,hi,scalar_failure h hf hi hr he t⟩
  obtain ⟨i,hj,he | ⟨_,he⟩⟩ := Tree.failed_fits he
  · exact ⟨i,i,hj,hj,point_failure h hf hi hj hr he t⟩
  · exact ⟨T.parent i,i,T.stays i hj,hj,edge_failure h hf hi (T.stays i hj) hj hr he t⟩

end Rank2.Internal.Bridge
