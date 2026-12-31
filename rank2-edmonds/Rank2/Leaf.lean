import Rank2.Split

/-! Transposition and the two branches of a single-cell pivot. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim
open Matrix Code Run

variable {I J K : Type} [Field K] [Fintype I] [Fintype J] {w n b H N : ℕ}

def flipCode (p : Solve I J) : Solve J I :=
  (Code.tr.seq p).seq (.pair .fst (.seq .snd .tr))

theorem flip_correct {p : Solve I J} (hp : Correct p w N b H)
    (hn : 0 < n) (hi : Fintype.card I ≤ n) (hj : Fintype.card J ≤ n) :
    Correct (flipCode p) (w + 26*(n*n)) N b H := by
  intro K _ _ g A ha
  obtain ⟨r,P,hr,hp⟩ := hp K g Aᵀ ha.transpose
  have htp := hp.transpose
  rw [transpose_transpose] at htp
  refine ⟨_,_,?_,htp⟩
  have h₁ := Code.tr_meets g A hn hj hi
  have h₂ := Code.tr_meets g P hn hj hi
  have hr₀ : Meets ((Code.fst : Code (Answer I J) _).run (height g) (r,P)) r 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hp₀ : Meets ((Code.snd : Code (Answer I J) _).run (height g) (r,P)) P 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  unfold Reads at h₁ h₂
  exact (seq_meets (seq_meets h₁ hr) (pair_meets hr₀ (seq_meets hp₀ h₂))).weaken
    (by omega) (by omega)

theorem pivot_zero : Pivot (0 : Matrix I J K) 0 0 := by
  let f : Fin 0 ↪ I := ⟨Fin.elim0,by intro a; exact Fin.elim0 a⟩
  let q : Fin 0 ↪ J := ⟨Fin.elim0,by intro a; exact Fin.elim0 a⟩
  exact ⟨f,q,fun _ _ _ => rfl,fun _ _ _ => rfl,Subsingleton.elim _ _,by simp⟩

def cellInv (A : Matrix Unit Unit K) : Matrix Unit Unit K :=
  Matrix.of fun _ _ => 1 / A () ()

theorem pivot_one {A : Matrix Unit Unit K} (ha : A () () ≠ 0) :
    Pivot A 1 (cellInv A) := by
  let f : Fin 1 ↪ Unit := ⟨fun _ => (),fun _ _ _ => Subsingleton.elim _ _⟩
  have he : A * cellInv A = 1 := by
    ext i j
    simp [Matrix.mul_apply,cellInv,ha]
  have h : ∀ i : Unit, i ∈ Set.range f := fun _ => ⟨0,rfl⟩
  refine ⟨f,f,fun j hj => (hj (h j)).elim,fun i hi => (hi (h i)).elim,?_,?_⟩
  · rw [he]
    ext i j
    simp [Matrix.one_apply, Subsingleton.elim i j]
  · rw [he,Matrix.one_mul]

def leaf : Solve Unit Unit :=
  let x : Code (Mat Unit Unit) Scalar := get .arg () ()
  .cond (.isZero x)
    (.pair (.number 0) (matrix fun _ _ => .lit false))
    (.pair (.number 1) (matrix fun _ _ => .divide (.lit true) x))

theorem leaf_correct : Correct leaf 18 N b H := by
  intro K _ _ g A ha
  have hx : Reads g Code.arg A A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hcell := get_meets () () hx
  let x : Code (Mat Unit Unit) Scalar := get .arg () ()
  have test : Meets ((Code.isZero x).run (height g) A) (decide (A () () = 0)) 5 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu : uBound N b + 2 ≤ peakBound N b H := by unfold peakBound; omega
  have hz : Fits g 1 0 0 := Fits.zero _ one_ne_zero (ValidScale.one _)
  by_cases h : A () () = 0
  · have ha₀ : A = 0 := by ext i j; exact h
    refine ⟨0,0,?_,by rw [ha₀]; exact pivot_zero⟩
    have h₀ : Meets ((Code.number 0 : Code (Mat Unit Unit) Index).run (height g) A) 0 1 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    have hv : Reads (A := Mat Unit Unit) g (matrix fun _ _ => .lit false) A
        (0 : Matrix Unit Unit K) 5 2 := by
      exact matrix_meets (w := 1) (fun _ _ => ⟨rfl,le_rfl,hz.height_le⟩)
    have hl := pair_meets h₀ (show Meets _ _ _ _ from hv)
    have he : Meets ((Code.isZero x).run (height g) A) true 5 0 := by simpa [h] using test
    apply Run.Meets.weaken (w := 5+(1+(1+5))) (h := max 0 (max 0 2))
    · apply cond_meets he
      exact hl
    · decide
    · omega
  · refine ⟨1,cellInv A,?_,pivot_one h⟩
    have h₁ : Meets ((Code.number 1 : Code (Mat Unit Unit) Index).run (height g) A) 1 1 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    obtain ⟨d,hd⟩ := Fits.of_height (show height g (A () ()) ≤ uBound N b from ha.small _ _)
    have hc : Computes g x A (A () ()) 4 d (uBound N b) :=
      ⟨hcell.weaken le_rfl (Nat.zero_le _),hd⟩
    obtain ⟨a,hdiv⟩ := (Computes.one (A := Mat Unit Unit) g A (d := 1) (b := 0) one_ne_zero (ValidScale.one _)).divide hc
    have hv : Reads g (matrix fun _ _ => .divide (.lit true) x) A
        (cellInv A) 11 (0+uBound N b+2) :=
      matrix_meets (w := 7) fun _ _ => hdiv.1
    have he : Meets ((Code.isZero x).run (height g) A) false 5 0 := by simpa [h] using test
    unfold Reads at hv
    apply Run.Meets.weaken (w := 5+(1+(1+11))) (h := max 0 (max 0 (0+uBound N b+2)))
    · apply cond_meets he
      exact pair_meets h₁ hv
    · decide
    · omega

end Rank2.Elim
