import Rank2.Power

/-! Padding and trimming. The fixed embeddings only specify static array
addresses. All reads of entries and all output stores occur in the program. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.MM
open Run Code

variable {I J S U V T : Type} {W : Wire}
  {K : Type} [Field K]
  (u : I ↪ U) (v : J ↪ V) (t : S ↪ T)

def slot {α : Type*} (u : I ↪ U) (f : I → α) (z : α) (i : U) : α := by
  classical
  exact if h : i ∈ Set.range u then f (Classical.choose h) else z

@[simp] theorem slot_up {α : Type*} (f : I → α) (z : α) (i : I) :
    slot u f z (u i) = f i := by
  classical
  have h : u i ∈ Set.range u := ⟨i,rfl⟩
  rw [slot, dite_eq_left h, u.injective (Classical.choose_spec h)]

theorem slot_out {α : Type*} (f : I → α) (z : α) {i : U} (h : i ∉ Set.range u) :
    slot u f z i = z := by
  rw [slot, dite_eq_right h]

def pad (M : Matrix I J K) : Matrix U V K :=
  Matrix.of fun i j => slot u (fun a => slot v (M a) 0 j) 0 i

@[simp] theorem pad_up (M : Matrix I J K) (a : I) (b : J) :
    pad u v M (u a) (v b) = M a b := by simp [pad]

theorem pad_mul [Fintype S] [Fintype T] (A : Matrix I S K) (B : Matrix S J K) :
    ((pad u t A) * (pad t v B)).submatrix u v = A*B := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective t t.injective
  · intro a ha
    simp [pad,slot_out _ _ _ ha]
  · intro a
    simp

variable [Fintype I] [Fintype J] [Fintype S] [Fintype U] [Fintype V] [Fintype T]

def padCode (p : Code W (Mat I J)) : Code W (Mat U V) :=
  matrix fun i j => slot u (fun a => slot v (fun b => get p a b) (Code.lit false) j) (Code.lit false) i

def trimCode : Code (Mat U V) (Mat I J) :=
  matrix fun a b => get .arg (u a) (v b)

def padProduct (p : Product U V T) : Product I J S :=
  ((Code.pair (padCode u t .fst) (padCode t v .snd)).seq p).seq (trimCode u v)

variable {g : Gauge K} [DecidableEq K] {d e : K} {b c w H : ℕ}

theorem pad_meets {p : Code W (Mat I J)} {x : W K} {M : Matrix I J K}
    (hp : Reads g p x M 0 (b+2)) (hm : Panel g d b M) :
    Reads g (padCode u v p) x (pad u v M) (matCost (Fintype.card U) (Fintype.card V) 4)
      (b+2) ∧ Panel g d b (pad u v M) := by
  apply matrix_computes hm.pos hm.bound
  intro i j
  have hz := (Computes.zero g x hm.pos hm.bound).weaken (by decide : 1 ≤ 4) le_rfl
  by_cases hi : i ∈ Set.range u
  · obtain ⟨a,rfl⟩ := hi
    by_cases hj : j ∈ Set.range v
    · obtain ⟨b,rfl⟩ := hj
      simpa only [slot_up,pad_up] using get_computes a b hp hm
    · simpa only [slot_up,pad,Matrix.of_apply,slot_out _ _ _ hj] using hz
  · simpa only [pad,Matrix.of_apply,slot_out _ _ _ hi] using hz

theorem trim_meets {M : Matrix U V K} (hm : Panel g d b M) :
    Reads g (trimCode u v) M (M.submatrix u v)
      (matCost (Fintype.card I) (Fintype.card J) 4) (b+2) ∧ Panel g d b (M.submatrix u v) := by
  apply matrix_computes hm.pos hm.bound
  intro i j
  have hr : Reads g Code.arg M M 0 (b+2) := ⟨rfl,le_rfl,Nat.zero_le _⟩
  exact get_computes (u i) (v j) hr hm


theorem valid_pad {p : Product U V T} (hp : Valid p w H) :
    Valid (padProduct u v t p)
      (matCost (Fintype.card U) (Fintype.card T) 4 +
       matCost (Fintype.card T) (Fintype.card V) 4 + w +
       matCost (Fintype.card I) (Fintype.card J) 4) H := by
  intro K _ _ g d e b c A B ha hb
  have hA : Reads g (.fst : Code (Args I J S) _) (A,B) A 0 (b+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  have hB : Reads g (.snd : Code (Args I J S) _) (A,B) B 0 (c+2) :=
    ⟨rfl,le_rfl,Nat.zero_le _⟩
  obtain ⟨h₁,h₁'⟩ := pad_meets u t hA ha
  obtain ⟨h₂,h₂'⟩ := pad_meets t v hB hb
  obtain ⟨h₃,h₃'⟩ := hp K g h₁' h₂'
  obtain ⟨h₄,h₄'⟩ := trim_meets u v h₃'
  rw [← pad_mul u v t A B]
  refine ⟨?_,h₄'⟩
  unfold Reads at h₁ h₂ h₃ h₄ ⊢
  exact (seq_meets (seq_meets (pair_meets h₁ h₂) h₃) h₄).weaken le_rfl (by omega)

theorem matCost_le {a b R : ℕ} (hab : a*b ≤ R) (ha : a ≤ R) : matCost a b 4 ≤ 8*R := by
  unfold matCost
  rw [mul_add, ← mul_assoc, show 4+2 = 6 by decide, show 8*R = R*6 + R*2 by ring]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ hab) (Nat.mul_le_mul_right _ ha)

namespace Formula
variable {i j k r L : ℕ} {F : Formula i j k r}

theorem padded_power (hf : F.Bounded L) (ha : Areas i j k r) (t : ℕ)
    (hi : Fintype.card I ≤ i^t) (hj : Fintype.card J ≤ j^t) (hk : Fintype.card S ≤ k^t) :
    ∃ p : Product I J S, Valid p ((constant i j k r L + 24)*(t+1)*r^t) (t*extra i j k r L) := by
  obtain ⟨ei,ej,ek⟩ := F.dims t
  obtain ⟨u⟩ := Function.Embedding.nonempty_of_card_le (hi.trans ei.ge)
  obtain ⟨v⟩ := Function.Embedding.nonempty_of_card_le (hj.trans ej.ge)
  obtain ⟨q⟩ := Function.Embedding.nonempty_of_card_le (hk.trans ek.ge)
  have h := valid_pad u v q (valid_power F hf ha t)
  rw [ei,ej,ek] at h
  have hn : i^t ≤ r^t := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_right _ ha.jPos).trans ha.ij) _
  have hs : k^t ≤ r^t := Nat.pow_le_pow_left
    ((Nat.le_mul_of_pos_right _ ha.jPos).trans ha.kj) _
  have hab := fun {a b : ℕ} (h : a*b ≤ r) =>
    show a^t*b^t ≤ r^t from by rw [← mul_pow]; exact Nat.pow_le_pow_left h _
  have h₁ := matCost_le (hab ha.ik) hn
  have h₂ := matCost_le (hab ha.kj) hs
  have h₃ := matCost_le ((Nat.mul_le_mul hi hj).trans (hab ha.ij)) (hi.trans hn)
  refine ⟨_, h.weaken ?_ le_rfl⟩
  calc
    _ ≤ 8*r^t + 8*r^t + constant i j k r L * (t+1)*r^t + 8*r^t :=
      Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) _) h₃
    _ ≤ _ + 24*t*r^t := Nat.le_add_right _ _
    _ = _ := by ring

end Formula
end Rank2.MM
