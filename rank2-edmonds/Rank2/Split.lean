import Rank2.MatrixCode

/-! A costed row split. For a matrix with two equal-sized groups of rows,
two half-height rank programs and three shapes of matrix multiplication
suffice. Repeated expressions in the syntax are charged each time. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Elim
open Matrix Run Code

abbrev Answer (I J : Type) := Both Index (Mat J I)
abbrev Solve (I J : Type) := Code (Mat I J) (Answer I J)
abbrev Half (I J : Type) := Both (Mat (I ⊕ I) J) (Answer I J)
abbrev Two (I J : Type) := Both (Half I J) (Answer I J)

structure Kit (I J : Type) where
  ij : MM.Product I I J
  ii : MM.Product I J I
  ji : MM.Product J I I

variable {I J : Type} [Fintype I] [Fintype J] {K : Type} [Field K]
    {N n b H w t : ℕ} {k : Kit I J}

def Kit.Valid (k : Kit I J) (w H : ℕ) : Prop :=
  MM.Valid k.ij w H ∧ MM.Valid k.ii w H ∧ MM.Valid k.ji w H

def uBound (N b : ℕ) := schurH N b
def vBound (N b : ℕ) := invH N (uBound N b)
def zBound (N b H : ℕ) := prodH N H (uBound N b) (vBound N b)
def sBound (N b H : ℕ) := uBound N b + prodH N H (zBound N b H) (uBound N b) + 3
def liftBound (N b H : ℕ) := vBound N b + prodH N H (vBound N b) (zBound N b H) + 3
def mergeBound (N b H : ℕ) :=
  vBound N b + prodH N H (liftBound N b H) (zBound N b H) + 3 + liftBound N b H
def peakBound (N b H : ℕ) := sBound N b H + mergeBound N b H + uBound N b + 4

def Correct (p : Solve I J) (w N b H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (A : Matrix I J K),
    Origin g N b A → ∃ (r : ℕ) (P : Matrix J I K),
      Meets (p.run (height g) A) (r,P) w (peakBound N b H) ∧ Pivot A r P

theorem Correct.weaken {p : Solve I J} (hp : Correct p t N b H) (ht : t ≤ w) :
    Correct p w N b H := by
  intro K _ _ g A ha
  obtain ⟨r,P,hr,hP⟩ := hp K g A ha
  exact ⟨r,P,hr.weaken ht le_rfl,hP⟩

def upper : Code (Mat (I ⊕ I) J) (Mat I J) := getRows Sum.inl id
def lower : Code (Mat (I ⊕ I) J) (Mat I J) := getRows Sum.inr id

def residualCode (k : Kit I J) : Code (Half I J) (Mat I J) :=
  let a := (Code.fst : Code (Half I J) _).seq upper
  let b := (Code.fst : Code (Half I J) _).seq lower
  let p := (Code.snd : Code (Half I J) _).seq .snd
  call .minusM b (call k.ii (call k.ij b p) a)

def mergeCode (k : Kit I J) : Code (Two I J) (Mat J (I ⊕ I)) :=
  let orig := (Code.fst : Code (Two I J) _).seq .fst
  let a := orig.seq upper
  let b := orig.seq lower
  let p := (Code.fst : Code (Two I J) _).seq (.seq .snd .snd)
  let q := (Code.snd : Code (Two I J) _).seq .snd
  let z := call .minusM q (call k.ji p (call k.ij a q))
  call .catCols (call .minusM p (call k.ji z (call k.ij b p))) z

def combine (k : Kit I J) : Code (Two I J) (Answer (I ⊕ I) J) :=
  .pair (.plus (.seq .fst (.seq .snd .fst)) (.seq .snd .fst)) (mergeCode k)

def splitRows (k : Kit I J) (q : Solve I J) : Solve (I ⊕ I) J :=
  (upper.seq q).keep (((residualCode k).seq q).keep (combine k))

structure SizeOK (I J : Type) [Fintype I] [Fintype J] (n N : ℕ) : Prop where
  pos : 0 < n
  left : Fintype.card (I ⊕ I) ≤ n
  right : Fintype.card J ≤ n
  total : n ≤ N

theorem SizeOK.i (h : SizeOK I J n N) : Fintype.card I ≤ n := by
  have hu := h.left
  rw [Fintype.card_sum] at hu
  omega

theorem SizeOK.iN (h : SizeOK I J n N) : Fintype.card I ≤ N :=
  h.i.trans h.total
theorem SizeOK.jN (h : SizeOK I J n N) : Fintype.card J ≤ N :=
  h.right.trans h.total

variable [DecidableEq K] {g : Gauge K} {M : Matrix (I ⊕ I) J K}
    {P Q : Matrix J I K} {r s : ℕ}

theorem residual_meets (hk : k.Valid w H) (hn : SizeOK I J n N)
    (h : Origin g N b M) (hp : Pivot M.toRows₁ r P) :
    Reads g (residualCode k) (M,r,P) (residual M.toRows₁ P M.toRows₂)
      (52*(n*n) + 2*w) (sBound N b H) := by
  let x : Half I J K := (M,r,P)
  have h₀ : Meets ((Code.fst : Code (Half I J) _).run (height g) x) M 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha : Expr g (Code.fst.seq upper) x M.toRows₁ (13*(n*n)) (uBound N b) :=
    ⟨(seq_meets h₀ (getRows_meets g M Sum.inl id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),h.top.small⟩
  have hb : Expr g (Code.fst.seq lower) x M.toRows₂ (13*(n*n)) (uBound N b) :=
    ⟨(seq_meets h₀ (getRows_meets g M Sum.inr id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),h.bottom.small⟩
  have hp' : Expr g (Code.snd.seq .snd) x P 0 (vBound N b) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hp.small h.top.small hn.iN⟩
  have hz := hb.mul hp' hk.1 hn.iN hn.jN hn.iN
  have hs := hb.sub (hz.mul ha hk.2.1 hn.iN hn.iN hn.jN) hn.pos hn.i hn.right
  exact hs.1.weaken (by omega) le_rfl


theorem merge_meets (hk : k.Valid w H) (hn : SizeOK I J n N)
    (h : Origin g N b M) (hp : Pivot M.toRows₁ r P)
    (hq : Pivot (residual M.toRows₁ P M.toRows₂) s Q) :
    Reads g (mergeCode k) ((M,r,P),s,Q) (merge M.toRows₁ P M.toRows₂ Q)
      (91*(n*n) + 6*w) (mergeBound N b H) := by
  let x : Two I J K := ((M,r,P),s,Q)
  have h₀ : Meets (((Code.fst : Code (Two I J) _).seq .fst).run (height g) x) M 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have ha : Expr g ((Code.fst.seq .fst).seq upper) x M.toRows₁ (13*(n*n)) (uBound N b) :=
    ⟨(seq_meets h₀ (getRows_meets g M Sum.inl id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),h.top.small⟩
  have hb : Expr g ((Code.fst.seq .fst).seq lower) x M.toRows₂ (13*(n*n)) (uBound N b) :=
    ⟨(seq_meets h₀ (getRows_meets g M Sum.inr id hn.pos hn.i hn.right)).weaken
      (by omega) (by exact Nat.zero_le _),h.bottom.small⟩
  have hp' : Expr g (Code.fst.seq (.seq .snd .snd)) x P 0 (vBound N b) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hp.small h.top.small hn.iN⟩
  have hq' : Expr g (Code.snd.seq .snd) x Q 0 (vBound N b) :=
    ⟨⟨rfl,le_rfl,Nat.zero_le _⟩,hq.small (h.next hp).small hn.iN⟩
  have hz := hb.mul hp' hk.1 hn.iN hn.jN hn.iN
  have ht := ha.mul hq' hk.1 hn.iN hn.jN hn.iN
  have hl := hq'.sub (hp'.mul ht hk.2.2 hn.jN hn.iN hn.iN) hn.pos hn.right hn.i
  have hf := hp'.sub (hl.mul hz hk.2.2 hn.jN hn.iN hn.iN) hn.pos hn.right hn.i
  exact (hf.cols hl hn.pos hn.right hn.left).1.weaken (by omega) le_rfl

theorem combine_meets (hk : k.Valid w H) (hn : SizeOK I J n N)
    (h : Origin g N b M) (hp : Pivot M.toRows₁ r P)
    (hq : Pivot (residual M.toRows₁ P M.toRows₂) s Q) :
    Meets ((combine k).run (height g) ((M,r,P),s,Q))
      (r+s,merge M.toRows₁ P M.toRows₂ Q) (1+(91*(n*n) + 6*w)) (mergeBound N b H) := by
  let sumCode : Code (Two I J) Index :=
    .plus (.seq .fst (.seq .snd .fst)) (.seq .snd .fst)
  have hr : Meets (sumCode.run (height g) ((M,r,P),s,Q)) (r+s) 1 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hu := merge_meets hk hn h hp hq
  unfold Reads at hu
  exact (pair_meets hr hu).weaken le_rfl (by omega)

omit [Field K] [DecidableEq K] in
theorem split_correct (hk : k.Valid w H) (hn : SizeOK I J n N)
    {q : Solve I J} (hq : Correct q t N b H) :
    Correct (splitRows k q) (2*t + 156*(n*n) + 8*w + 1) N b H := by
  intro K _ _ g M h
  obtain ⟨r,P,hr,hp⟩ := hq K g M.toRows₁ h.top
  obtain ⟨s,Q,hs,hu⟩ := hq K g _ (h.next hp)
  have hai := getRows_meets g M Sum.inl id hn.pos hn.i hn.right
  have hbi := residual_meets hk hn h hp
  have hc := combine_meets hk hn h hp hu
  have ho := hp.merge hu
  rw [fromRows_toRows] at ho
  refine ⟨_,_,?_,ho⟩
  unfold Reads at hai hbi
  have ha := seq_meets hai hr
  have hb := seq_meets hbi hs
  exact (keep_meets ha (keep_meets hb hc)).weaken (by omega) (by unfold peakBound; omega)

end Rank2.Elim
