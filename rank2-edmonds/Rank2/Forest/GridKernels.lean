import Rank2.Forest.GridPost

/-! A common dense-kernel implementation at each of the three scales. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Triple
open Large Elim

abbrev Engine (N w C G : ℕ) := Scheme (2*N) w (C*(2*N)) (G*(4*(2*N)))

theorem engines {s : ℝ} (hs : 2 < s) (hm : MM.Speed 1 1 1 s) :
    ∃ (C G : ℕ) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n →
      ∃ (w : ℕ) (_ : Engine n w C G), (w:ℝ) ≤ A * (n:ℝ)^s := by
  classical
  obtain ⟨C,w,hw,h₀⟩ := Elim.table hm
  obtain ⟨G,D,t,hd,ht,h₁⟩ := gauss_table (speed_of_square hs hm)
  refine ⟨C,G,(13+C+D)*(2:ℝ)^s,by positivity,fun n hn => ?_⟩
  let N := 2*n
  have hn' : 0 < N := by unfold N;omega
  let mm : ∀ {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
      [Online.Address I] [Online.Address J] [Online.Address S], MM.Product I J S :=
    fun {I J S} _ _ _ _ _ _ =>
      if h : Fintype.card I ≤ N ∧ Fintype.card J ≤ N ∧ Fintype.card S ≤ N then
        (hw N hn' I J S h.1 h.2.1 h.2.2).choose
      else Code.matrix fun _ _ => .lit false
  let ga : ∀ {I J : Type} [Fintype I] [Fintype J]
      [Online.Address I] [Online.Address J], Elim.Solve I J :=
    fun {I J} _ _ _ _ =>
      if h : Fintype.card I ≤ N ∧ Fintype.card J ≤ N then
        (ht N hn' I J h.1 h.2).choose
      else .pair (.number 0) (Code.matrix fun _ _ => .lit false)
  refine ⟨13*(N*N)+w N+t N,⟨hn',by unfold N;omega,@mm,@ga,?_,?_⟩,?_⟩
  · intro I J S _ _ _ _ _ _ hi hj hl
    simp only [mm,dite_eq_left (show Fintype.card I ≤ N ∧ Fintype.card J ≤ N ∧
      Fintype.card S ≤ N from ⟨hi,hj,hl⟩)]
    exact (hw N hn' I J S hi hj hl).choose_spec.weaken (by omega) le_rfl
  · intro I J _ _ _ _ hi hj
    simp only [ga,dite_eq_left (show Fintype.card I ≤ N ∧ Fintype.card J ≤ N from ⟨hi,hj⟩)]
    intro K _ _ g b A hA
    obtain ⟨r,P,he,hp⟩ := (ht N hn' I J hi hj).choose_spec K g b A hA
    exact ⟨r,P,he.weaken (by omega) le_rfl,hp⟩
  · have hN : (N:ℝ)^s = (2:ℝ)^s*(n:ℝ)^s := by
      unfold N;push_cast;exact Real.mul_rpow (by norm_num) (by positivity)
    rw [mul_assoc (13 + _ + _),← hN]
    push_cast
    linarith only [square_le hn' hs.le,h₀ N,h₁ N]

end Rank2.Triple
