import Rank2.Dyadic

/-! Transfer of a selected inverse from the padded square to a rectangular
input. A zero padding row or column cannot be a pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim
open Matrix MM Run Code
variable {I J T K : Type} [Fintype I] [Fintype J] [Fintype T] [Field K]
    {r b w H N n : ℕ} {g : Gauge K} {A : Matrix I J K} {R : Matrix T T K}
    {u : I ↪ T} {v : J ↪ T}

omit [Fintype T] in
theorem pad_small (u : I ↪ T) (v : J ↪ T) (ha : Small g b A) :
    Small g (b+2) (pad u v A) := by
  have hz := (Fits.zero g (d := 1) (b := 0) one_ne_zero (ValidScale.one _)).height_le
  intro i j
  by_cases hi : i ∈ Set.range u
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j ∈ Set.range v
    · obtain ⟨l,rfl⟩ := hj
      rw [pad_up]
      exact (ha a l).trans (Nat.le_add_right ..)
    · simp only [pad,Matrix.of_apply,slot_up,slot_out _ _ _ hj]
      omega
  · simp only [pad,Matrix.of_apply,slot_out _ _ _ hi]
    omega

omit [Fintype I] in
theorem mul_pad (A : Matrix I J K) (u : I ↪ T) (v : J ↪ T) (R : Matrix T T K) :
    A * R.submatrix v u = (pad u v A * R).submatrix u u := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  apply Fintype.sum_of_injective v v.injective
  · intro a ha
    simp [pad,slot_out _ _ _ ha]
  · intro a
    simp

theorem sandwich_pad (A : Matrix I J K) (u : I ↪ T) (v : J ↪ T) (R : Matrix T T K) :
    A * R.submatrix v u * A = (pad u v A * R * pad u v A).submatrix u v := by
  rw [mul_pad]
  ext i j
  rw [Matrix.submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
  apply Fintype.sum_of_injective u u.injective
  · intro a ha
    simp [pad,slot_out _ _ _ ha]
  · intro a
    simp

omit [Fintype I] [Fintype T] in
theorem restrict_emb {f : Fin r ↪ T} (h : ∀ i, f i ∈ Set.range u) :
    ∃ k : Fin r ↪ I, ∀ i, u (k i) = f i := by
  choose k hk using h
  exact ⟨⟨k,fun i j he => f.injective ((hk i).symm.trans ((congrArg u he).trans (hk j)))⟩,hk⟩

theorem unpad (hp : Pivot (pad u v A) r R) : Pivot A r (R.submatrix v u) := by
  obtain ⟨f,q,h⟩ := hp
  have hf (i : Fin r) : f i ∈ Set.range u := by
    by_contra hn
    have hx : (pad u v A * R) (f i) (f i) = 1 :=
      (congrArg (fun M => M i i) h.onRows).trans (one_apply_eq i)
    simp [Matrix.mul_apply, pad,slot_out _ _ _ hn] at hx
  have hq (i : Fin r) : q i ∈ Set.range v := by
    by_contra hn
    have hx : (R * pad u v A) (q i) (q i) = 1 :=
      (congrArg (fun M => M i i) h.onCols).trans (one_apply_eq i)
    have he (j : T) : pad u v A j (q i) = 0 := by
      by_cases hj : j ∈ Set.range u
      · obtain ⟨a,rfl⟩ := hj
        simp [pad,slot_out _ _ _ hn]
      · simp [pad,slot_out _ _ _ hj]
    simp [Matrix.mul_apply,he] at hx
  obtain ⟨f',hf'⟩ := restrict_emb hf
  obtain ⟨q',hq'⟩ := restrict_emb hq
  refine ⟨f',q',?_,?_,?_,?_⟩
  · intro j hj i
    apply h.offRow
    rintro ⟨l,hl⟩
    exact hj ⟨l,v.injective ((hq' l).trans hl)⟩
  · intro i hi j
    apply h.offCol
    rintro ⟨l,hl⟩
    exact hi ⟨l,u.injective ((hf' l).trans hl)⟩
  · rw [mul_pad, ← h.onRows]
    ext a l
    simp [hf']
  · rw [sandwich_pad,h.exact]
    ext i j
    exact pad_up u v A i j


def rectangular (u : I ↪ T) (v : J ↪ T) (p : Solve T T) : Solve I J :=
  ((padCode u v Code.arg).seq p).seq (.pair .fst (.seq .snd (getRows v u)))

def limit (N b H : ℕ) := vol N b + 2 + peakBound N (b+2) H

def Gauss (p : Solve I J) (w N H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ) (A : Matrix I J K),
    Small g b A → ∃ (r : ℕ) (P : Matrix J I K),
      Meets (p.run (height g) A) (r,P) w (limit N b H) ∧ Pivot A r P

omit [Field K] in
theorem rectangular_correct (u : I ↪ T) (v : J ↪ T) {p : Solve T T}
    (hp : ∀ b, Correct p w N b H) (hn : 0 < N)
    (ht : Fintype.card T + Fintype.card T ≤ N) :
    Gauss (rectangular u v p) (w + 26*(N*N)) N H := by
  intro K _ _ g b A ha
  have hT : Fintype.card T ≤ N := by omega
  have hi := (Fintype.card_le_of_embedding u).trans hT
  have hj := (Fintype.card_le_of_embedding v).trans hT
  have h₀ := Origin.init ht (pad_small u v ha)
  obtain ⟨r,R,hm,hR⟩ := hp _ K g _ h₀
  refine ⟨_,_,?_,unpad hR⟩
  obtain ⟨d,hd⟩ := ha.panel hi hj
  have ha' : Reads g Code.arg A A 0 (vol N b + 2) := ⟨rfl,le_rfl,Nat.zero_le _⟩
  have h₁ := ((pad_meets u v ha' hd).1).weaken (Code.area hn hT hT (by decide)) le_rfl
  have h₂ := getRows_meets g R v u hn hj hi
  have hr₀ : Meets ((Code.fst : Code (Answer T T) _).run (height g) (r,R)) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hr₁ : Meets ((Code.snd : Code (Answer T T) _).run (height g) (r,R)) R 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold Reads at h₁ h₂
  exact (seq_meets (seq_meets h₁ hm) (pair_meets hr₀ (seq_meets hr₁ h₂))).weaken
    (by omega) (by unfold limit; omega)

end Rank2.Elim
