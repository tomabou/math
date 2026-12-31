import Rank2.Large.Catalog

/-! A simultaneous table of witnesses at the small consecutive colour
numbers used in the progress argument. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Assemble
open Flow Finset
variable {I E K : Type} [Field K] [DecidableEq K] [DecidableEq I] [Fintype I]
  [DecidableEq E] [Fintype E] {q C b n i : ℕ} {A : Matrix I E K} {g : Gauge K}
  {S : Finset E} {p : Catalog I E}

abbrev Profile (E : Type) := ∀ n, Paint.Masks n E
def bundle (P : Profile E) (n : ℕ) := (P n).1
def cutAt (P : Profile E) (n : ℕ) := (P n).2

def Complete (G : Ground E) (S : Finset E) (q n : ℕ) (P : Profile E) :=
  ∀ i < n, Near G S (Paint.error q) (bundle P i) (cutAt P i)

def profiles (p : Catalog I E) (S : Finset E) : ℕ → Flow (Mat I E) (Mat I E) (Profile E)
  | 0 => ret (fun _ => (fun _ => ∅,∅))
  | n+1 => (profiles p S n).bind fun P =>
    (p.sample n S).bind fun m => note (.number n) (Function.update P n m)

omit [DecidableEq I] in
theorem profiles_spec (hp : Valid q C p) (ha : Small g b A) (S : Finset E)
    (hn : n ≤ 4*q^2) :
    ∃ P, Complete (cols A) S q n P ∧
      Holds (profiles p S n) (height g) A A P (n*(q^1093+1)) (Paint.peak q b) := by
  induction n with
  | zero =>
    exact ⟨_,fun _ h => (Nat.not_lt_zero _ h).elim,
      (ret_spec _ _ _).weaken (Nat.zero_le _) (Nat.zero_le _)⟩
  | succ n ih =>
    obtain ⟨P,hP,hw⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨J,B,hN,hm⟩ := hp.paint n (Nat.le_of_succ_le hn) _ g b A S ha
    rw [profiles,Nat.succ_mul]
    have hu : Run.Meets ((Code.number n : Code (Mat I E) Index).run (height g) A)
        n 1 0 := ⟨rfl,le_rfl,le_rfl⟩
    refine ⟨Function.update P n (J,B),?_,
      Holds.weaken (Holds.bind hw (Holds.bind hm (note_spec hu _))) le_rfl (by omega)⟩
    intro i hi
    unfold bundle cutAt
    by_cases he : i = n
    · subst i
      rw [Function.update_self]
      exact hN
    · rw [Function.update_of_ne he]
      exact hP _ (by omega)

theorem colours_le (hq : 2000 ≤ q) : colours q ≤ 4*q^2 := by
  have hs : 2 ≤ q^2 := (show 2 ≤ q by omega).trans (Nat.le_self_pow (by decide) q)
  unfold colours
  omega

theorem key_bound (hi : i < q^2) :
    q^2+2*i+2 < colours q ∧ q^2+2*i+1 < colours q := by
  unfold colours; omega

variable {G : Ground E} {P : Profile E}

def sampleAt (P : Profile E) (q i : ℕ) := cutAt P (q^2+2*i)

def smaller (P : Profile E) (q i : ℕ) :=
  sampleAt P q i ∩ sampleAt P q (i+1)

def widthLimit (q : ℕ) := 2*q^398 + (3*q^2+1)*Paint.error q

omit [Fintype E] in
theorem Complete.sparse (h : Complete G S q (colours q) P) (hq : 0 < q)
    (he : S.card ≤ 2*q^400) :
    ∃ i < q^2, (sampleAt P q i \ smaller P q i).card ≤ widthLimit q := by
  have hp := pow_pos hq 2
  obtain ⟨i,hi,hb⟩ := narrow_pair (G := G) (S := S) (η := Paint.error q) hp
    (fun i => bundle P (q^2+2*i)) (sampleAt P q)
    (fun i hi => h _ (by unfold colours; omega))
  refine ⟨i,hi,Nat.le_of_mul_le_mul_left ?_ hp⟩
  apply hb.trans
  exact (Nat.add_le_add_right he _).trans (by unfold widthLimit; ring_nf; exact le_rfl)

omit [Fintype E] in
theorem Complete.left (h : Complete G S q (colours q) P) (hi : i < q^2) :
    Near G S (Paint.error q) (bundle P (q^2+2*i)) (sampleAt P q i) :=
  h _ ((Nat.lt_succ_self _).trans (key_bound hi).2)

omit [Fintype E] in
theorem Complete.right (h : Complete G S q (colours q) P) (hi : i < q^2) :
    Near G S (Paint.error q) (bundle P (q^2+2*i+2)) (sampleAt P q (i+1)) := by
  unfold sampleAt
  rw [show q^2+2*(i+1) = q^2+2*i+2 by omega]
  exact h _ (key_bound hi).1

omit [Fintype E] in
theorem Complete.rank_le (h : Complete G S q (colours q) P) (hq : 0 < q)
    (he : S.card ≤ 2*q^400) (hi : i < q^2) :
    G.r (sampleAt P q i) ≤ 2*q^398 + Paint.error q := by
  have hp := pow_pos hq 2
  have hb := (h.left hi).rank_le
  apply Nat.le_of_mul_le_mul_left _ hp
  rw [Nat.mul_add]
  refine (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans (hb.trans ?_)
  exact Nat.add_le_add (he.trans (by ring_nf; exact le_rfl)) (Nat.le_mul_of_pos_left _ hp)

end Rank2.Large.Assemble
