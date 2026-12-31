import Rank2.Internal.ValueSplit

/-! A cell and the transpose step preserve both the pivot order and the
value of its determinant. The empty minor has determinant one. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Matrix Elim Run Code

variable {I J : Type} [Fintype I] [Fintype J] {K : Type} [Field K] [DecidableEq K]
  {N n b H w : ℕ}

def reversePositions : Code (Ticket I J) (Both (Positions J I) Scalar) :=
  .pair (.pair (.seq .snd (.seq .fst .snd)) (.seq .snd (.seq .fst .fst))) (.seq .snd .snd)

def flip (q : Collect I J) : Collect J I :=
  (Code.tr.seq q).seq (.pair (.pair (.seq .fst .fst) (.seq (.seq .fst .snd) .tr))
    reversePositions)

theorem flip_good {q : Collect I J} (hq : Good q w N b H)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    Good (flip q) (w+26*(n*n)) N b H := by
  intro K _ _ h A ha
  obtain ⟨r,P,f,g,p,d,hr,hp,hf,hg⟩ := hq K h Aᵀ ha.transpose
  have he := hp.transpose
  rw [transpose_transpose] at he
  refine ⟨_,_,_,_,_,_,?_,he,hg,hf⟩
  have h₁ := Code.tr_meets h A hn hj hi
  have h₂ := Code.tr_meets h P hn hj hi
  let x : Ticket I J K := ((r,P),(p,d),(Aᵀ.submatrix f g).det)
  have hr₀ : Meets ((Code.fst.seq .fst : Code (Ticket I J) _).run (height h) x) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hp₀ : Meets ((Code.fst.seq .snd : Code (Ticket I J) _).run (height h) x) P 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hy : Meets (reversePositions.run (height h) x) ((d,p),(A.submatrix g f).det) 0 0 := by
    rw [← (A.submatrix g f).det_transpose, Matrix.transpose_submatrix]
    exact ⟨rfl,le_rfl,le_rfl⟩
  unfold Reads at h₁ h₂
  exact (seq_meets (seq_meets h₁ hr)
    (pair_meets (pair_meets hr₀ (seq_meets hp₀ h₂)) hy)).weaken (by omega) (by omega)

abbrev Cell := Both (Mat Unit Unit) (Answer Unit Unit)

def position : Code Cell (Table Unit Index) := .tab fun _ => .seq .snd .fst

def scalar : Code Cell Scalar :=
  .cond (.le (.seq .snd .fst) (.number 0)) (.lit true) (get .fst () ())

def first : Collect Unit Unit :=
  .keep leaf (.pair .snd (.pair (.pair position position) scalar))

theorem mark_cell {r : ℕ} (f : Fin r ↪ Unit) : Marks f (fun _ => r) := by
  have ht := Fintype.card_le_of_embedding f
  simp at ht
  constructor
  · intro a
    omega
  · intro _ hn
    by_contra hr
    exact hn ⟨⟨0,Nat.pos_of_ne_zero hr⟩,rfl⟩

theorem scalar_ok {h : Gauge K} {A P : Matrix Unit Unit K} {r : ℕ}
    (_ha : Origin h N b A) (f g : Fin r ↪ Unit) :
    Meets (scalar.run (height h) (A,r,P)) (A.submatrix f g).det 7 (peakBound N b H) := by
  have ht : Meets ((Code.le (.seq .snd .fst) (.number 0) : Code Cell Flag).run
      (height h) (A,r,P)) (decide (r ≤ 0)) 2 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr := Fintype.card_le_of_embedding f
  simp at hr
  have hm : uBound N b + 2 ≤ peakBound N b H := by unfold peakBound; omega
  apply Meets.weaken (h := max 0 (uBound N b + 2)) (w := 2+(1+4))
  · apply cond_meets ht
    rcases (show r = 0 ∨ r = 1 by omega) with h₀ | h₁
    · subst r
      rw [Matrix.det_isEmpty]
      have hh := (Fits.one h (d := 1) (b := 0) one_ne_zero (ValidScale.one _)).height_le
      exact ⟨rfl,by change 1 ≤ 4; decide,hh.trans (by omega)⟩
    · subst r
      rw [Matrix.det_fin_one]
      exact ⟨rfl,le_rfl,Nat.zero_le _⟩
  · exact le_rfl
  · omega

theorem first_good : Good first 29 N b H := by
  intro K _ _ h A ha
  obtain ⟨r,P,hr,f,g,hp⟩ := leaf_correct (N := N) (b := b) (H := H) K h A ha
  have ht : Meets ((Code.snd : Code Cell _).run (height h) (A,r,P)) (r,P) 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hx : Meets (position.run (height h) (A,r,P)) (fun _ => r) 2 0 := by
    have h₀ : Meets ((Code.snd.seq .fst : Code Cell _).run (height h) (A,r,P)) r 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    apply Meets.weaken (w := Fintype.card Unit*(0+2)) (h := 0)
    · apply Code.tab_meets
      exact fun _ => h₀
    · simp
    · exact le_rfl
  have hy := scalar_ok (H := H) (P := P) ha f g
  exact ⟨_,_,_,_,_,_,(keep_meets hr (pair_meets ht (pair_meets (pair_meets hx hx) hy))).weaken
    le_rfl (by omega),hp,mark_cell f,mark_cell g⟩

end Rank2.Value
