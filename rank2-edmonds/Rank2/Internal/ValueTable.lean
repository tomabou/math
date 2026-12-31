import Rank2.Internal.ValueLeaf

/-! Dyadic padding does not change the order of the named pivot rows or pivot
columns. Both lists are restricted back to the original array explicitly. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Value
open Matrix Elim MM Code Run

theorem powers {w : ℕ → ℕ} {C : ℕ} (h : SquareTable w C) (t : ℕ) :
    ∃ (T : Type) (_ : Fintype T), Fintype.card T = 2^t ∧
      ∃ p : Collect T T, ∀ N : ℕ, 2^t ≤ N → ∀ b : ℕ,
        Good p (2*recurrence w t) N b (C*N) := by
  induction t with
  | zero =>
    exact ⟨Unit,inferInstance,by simp,first,fun _ _ _ => first_good.weaken (by change 29 ≤ 36; decide)⟩
  | succ t ih =>
    obtain ⟨T,ft,ht,p,hp⟩ := ih
    let n : ℕ := 2^(t+1)
    have hn : 0 < n := by unfold n; positivity
    have hd : Fintype.card (T ⊕ T) = n := by
      unfold n
      rw [Fintype.card_sum,ht,pow_succ,mul_two]
    have hi : Fintype.card T ≤ n := by rw [← hd,Fintype.card_sum]; omega
    obtain ⟨k,hk⟩ := h.kit hn hi hi
    obtain ⟨l,hl⟩ := h.kit hn hi hd.le
    refine ⟨T ⊕ T,inferInstance,hd,expand l (flip (expand k p)),?_⟩
    intro N hN b
    have h₀ := hp N (ht.ge.trans (hi.trans hN)) b
    have h₁ := expand_good (hk N hN) ⟨hn,hd.le,hi,hN⟩ h₀
    have h₂ := flip_good h₁ hn hd.le hi
    have h₃ := expand_good (hl N hN) ⟨hn,hd.le,hd.le,hN⟩ h₂
    refine h₃.weaken ?_
    rw [recurrence]
    dsimp only [n]
    omega

variable {I J T K : Type} [Field K] [Fintype I] [Fintype J] [Fintype T]
    {g : Gauge K} {u : I ↪ T} {v : J ↪ T} {r w N b H : ℕ}
    {A : Matrix I J K} {P : Matrix T T K} {f e : Fin r ↪ T}

omit [Fintype I] [Fintype J] in
theorem in_pad (hp : Pinned (pad u v A) P f e) :
    (∀ a, f a ∈ Set.range u) ∧ (∀ a, e a ∈ Set.range v) := by
  constructor
  · intro a
    by_contra hn
    have hx : (pad u v A * P) (f a) (f a) = 1 :=
      (congrArg (fun M => M a a) hp.onRows).trans (one_apply_eq a)
    simp [Matrix.mul_apply, pad,slot_out _ _ _ hn] at hx
  · intro a
    by_contra hn
    have hx : (P * pad u v A) (e a) (e a) = 1 :=
      (congrArg (fun M => M a a) hp.onCols).trans (one_apply_eq a)
    have he (j : T) : pad u v A j (e a) = 0 := by
      by_cases hj : j ∈ Set.range u
      · obtain ⟨l,rfl⟩ := hj
        simp [pad,slot_out _ _ _ hn]
      · simp [pad,slot_out _ _ _ hj]
    simp [Matrix.mul_apply,he] at hx

omit [Fintype I] [Fintype T] in
theorem Marks.shrink {p : T → ℕ} {i : Fin r ↪ I} (hp : Marks f p)
    (hi : ∀ a, u (i a) = f a) : Marks i (p ∘ u) := by
  constructor
  · intro a
    exact (congrArg p (hi a)).trans (hp.image _)
  · intro j hj
    apply hp.rest
    exact fun ⟨a,ha⟩ => hj ⟨a,u.injective ((hi a).trans ha)⟩

abbrev Cargo (I J : Type) := Both (Positions I J) Scalar
abbrev Carry (I J : Type) := Code (Mat I J) (Cargo I J)

def project (u : I ↪ T) (v : J ↪ T) : Code (Ticket T T) (Cargo I J) :=
  .pair (.pair (.tab fun i => (.seq .snd (.seq .fst .fst) : Code (Ticket T T)
    (Table T Index)).atIdx (u i)) (.tab fun j => (.seq .snd (.seq .fst .snd) :
      Code (Ticket T T) (Table T Index)).atIdx (v j))) (.seq .snd .snd)

def strip (u : I ↪ T) (v : J ↪ T) (q : Collect T T) : Carry I J :=
  ((padCode u v .arg).seq q).seq (project u v)

theorem project_ok [DecidableEq K] (g : Gauge K) (u : I ↪ T) (v : J ↪ T) (x : Ticket T T K) :
    Meets ((project u v).run (height g) x)
      ((x.2.1.1 ∘ u,x.2.1.2 ∘ v),x.2.2) (Fintype.card I*4+Fintype.card J*4) 0 := by
  have hr : Meets ((Code.snd.seq (.seq .fst .fst) :
      Code (Ticket T T) (Table T Index)).run (height g) x) x.2.1.1 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hc : Meets ((Code.snd.seq (.seq .fst .snd) :
      Code (Ticket T T) (Table T Index)).run (height g) x) x.2.1.2 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have hy : Meets ((Code.snd.seq .snd : Code (Ticket T T) Scalar).run (height g) x) x.2.2 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  apply pair_meets (w' := 0) (b := 0) (b' := 0)
  · apply pair_meets (b := 0) (b' := 0)
    · apply Code.tab_meets (w := 2)
      exact fun i => atIdx_meets (u i) hr
    · apply Code.tab_meets (w := 2)
      exact fun j => atIdx_meets (v j) hc
  · exact hy

def Chosen (q : Carry I J) (w N H : ℕ) : Prop :=
  ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (b : ℕ) (A : Matrix I J K),
    Small g b A → ∃ (r : ℕ) (i : Fin r ↪ I) (j : Fin r ↪ J) (x : I → ℕ) (y : J → ℕ),
      Meets (q.run (height g) A) ((x,y),(A.submatrix i j).det) w (limit N b H) ∧
      A.rank = r ∧ (A.submatrix i j).det ≠ 0 ∧ Marks i x ∧ Marks j y

theorem strip_ok (u : I ↪ T) (v : J ↪ T) {q : Collect T T}
    (hq : ∀ b, Good q w N b H) (hn : 0 < N)
    (ht : Fintype.card T + Fintype.card T ≤ N) :
    Chosen (strip u v q) (w + 21*(N*N)) N H := by
  intro K _ _ g b A ha
  have hT : Fintype.card T ≤ N := by omega
  have hi := (Fintype.card_le_of_embedding u).trans hT
  have hj := (Fintype.card_le_of_embedding v).trans hT
  have h₀ := Origin.init ht (pad_small u v ha)
  obtain ⟨r,P,f,e,p,q',hm,hP,hf,he⟩ := hq _ K g _ h₀
  obtain ⟨h₁,h₂⟩ := in_pad hP
  obtain ⟨i,hi'⟩ := restrict_emb h₁
  obtain ⟨j,hj'⟩ := restrict_emb h₂
  have hh : A.submatrix i j = (pad u v A).submatrix f e := by
    ext a d
    simp [← hi',← hj']
  have hr := (unpad (u := u) (v := v) (A := A) (R := P) (r := r) ⟨_,_,hP⟩).rank
  refine ⟨_,_,_,_,_,?_,hr,by rw [hh]; exact hP.det,hf.shrink hi',he.shrink hj'⟩
  obtain ⟨d,hd⟩ := ha.panel hi hj
  have ha' : Reads g Code.arg A A 0 (vol N b + 2) := ⟨rfl,le_rfl,Nat.zero_le _⟩
  have h₃ := ((pad_meets u v ha' hd).1).weaken (Code.area hn hT hT (by decide)) le_rfl
  have hsq : N ≤ N*N := Nat.le_mul_of_pos_left _ hn
  rw [hh]
  unfold Reads at h₃
  exact (seq_meets (seq_meets h₃ hm) (project_ok g u v _)).weaken
    (by omega) (by unfold limit; omega)

end Rank2.Value
