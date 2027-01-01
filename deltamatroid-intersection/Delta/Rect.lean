module

public import Delta.Build
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! Zero padding and blocking. Only the short dimension is padded to a square.
The long dimension may be an outer dimension or the summation dimension. -/
@[expose] public section

namespace Delta
open Matrix View Function
noncomputable section

variable {F X I J K I' J' K' : Type*} [Field F] {Γ : View X F} {r : Rate}
variable {b m : ℕ}

def pad (i : I ↪ I') (j : J ↪ J') (A : Matrix I J F) : Matrix I' J' F :=
  of (extend i (fun u => extend j (A u) 0) 0)

@[simp] theorem pad_hit (i : I ↪ I') (j : J ↪ J') (A : Matrix I J F) (u v) :
    pad i j A (i u) (j v) = A u v := by
  simp [pad, i.injective.extend_apply, j.injective.extend_apply]

theorem pad_miss (i : I ↪ I') (j : J ↪ J') (A : Matrix I J F) {u : I'}
    (h : u ∉ Set.range i) (v : J') : pad i j A u v = 0 := by
  simp only [pad, of_apply, extend_apply' _ _ u h, Pi.zero_apply]

theorem View.Mat.pad {A : X → Matrix I J F} (h : Γ.Mat A) (i : I ↪ I') (j : J ↪ J') :
    Γ.Mat fun w => Delta.pad i j (A w) := by
  intro u v
  by_cases hu : u ∈ Set.range i
  · obtain ⟨a,rfl⟩ := hu
    by_cases hv : v ∈ Set.range j
    · obtain ⟨b,rfl⟩ := hv
      exact (h a b).congr fun _ _ => (pad_hit _ _ _ _ _).symm
    · exact Γ.zero.congr fun _ _ => by
        simp only [Delta.pad, of_apply, i.injective.extend_apply, extend_apply' _ _ v hv, Pi.zero_apply]
  · exact Γ.zero.congr fun _ _ => (pad_miss _ _ _ hu _).symm

theorem pad_product [Fintype J] [Fintype J'] (A : Matrix I J F) (B : Matrix J K F)
    (i : I ↪ I') (j : J ↪ J') (k : K ↪ K') (a c) :
    (pad i j A * pad j k B) (i a) (k c) = (A * B) a c := by
  simp only [Matrix.mul_apply]
  symm
  apply Fintype.sum_of_injective j j.injective
  · intro l hl; rw [pad_miss _ _ _ hl, mul_zero]
  · intro l; rw [pad_hit, pad_hit]

theorem View.Mat.sub {A : X → Matrix I J F} (h : Γ.Mat A) (i : I' → I) (j : J' → J) :
    Γ.Mat fun w => (A w).submatrix i j := fun _ _ => h _ _

theorem View.Mat.tr {A : X → Matrix I J F} (h : Γ.Mat A) : Γ.Mat fun w => (A w)ᵀ :=
  fun _ _ => h _ _

theorem View.Mat.congr {A B : X → Matrix I J F} (h : Γ.Mat A)
    (e : ∀ w, Γ.live w → A w = B w) : Γ.Mat B :=
  fun i j => (h i j).congr fun w hw => by rw [e w hw]

variable [Fintype I] [Fintype J] [Fintype K]

theorem squareMul {A : X → Matrix I J F} {B : X → Matrix J K F}
    (ha : Γ.Mat A) (hb : Γ.Mat B) (pos : 0 < b) (lim : b ≤ r.limit)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b) :
    BuildMat r Γ (r.price*b*b) fun w => A w * B w := by
  obtain ⟨i⟩ := Embedding.nonempty_of_card_le (β := Fin b) (by simpa using hi : Fintype.card I ≤ _)
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le (β := Fin b) (by simpa using hj : Fintype.card J ≤ _)
  obtain ⟨k⟩ := Embedding.nonempty_of_card_le (β := Fin b) (by simpa using hk : Fintype.card K ≤ _)
  apply Plan.square (n := 0) pos lim (ha.pad i j) (hb.pad j k)
  apply Plan.done
  intro a c
  exact (block_has _ _ (i a, k c)).congr fun w _ => pad_product _ _ _ _ _ _ _

theorem chunks (hm : Fintype.card I ≤ m) (hp : 0 < b) :
    Nonempty (I ↪ Fin (m/b+1) × Fin b) := by
  apply Embedding.nonempty_of_card_le
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h₁ := Nat.mod_add_div m b
  have h₂ := Nat.mod_lt m hp
  rw [add_mul, one_mul, mul_comm (m/b)]
  omega

theorem chunk_cost (M m b : ℕ) (hb : b ≤ m) :
    (m/b+1) * (M*b*b) ≤ 2*M*m*b := by
  have h : (m/b+1) * b ≤ 2*m := by
    rw [add_mul, one_mul, two_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) hb
  calc
    _ = ((m/b+1)*b)*(M*b) := by ring
    _ ≤ 2*m*(M*b) := Nat.mul_le_mul_right _ h
    _ = _ := by ring

theorem tallMul {A : X → Matrix I J F} {B : X → Matrix J K F}
    (ha : Γ.Mat A) (hb : Γ.Mat B) (pos : 0 < b) (lim : b ≤ r.limit) (hbm : b ≤ m)
    (hi : Fintype.card I ≤ m) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ b) :
    BuildMat r Γ (2*r.price*m*b) fun w => A w * B w := by
  obtain ⟨i⟩ := chunks hi pos
  let A' := fun (t : Fin (m/b+1)) w =>
    (pad i (Embedding.refl _) (A w)).submatrix (fun a => (t,a)) id
  have h (t : Fin (m/b+1)) :
      BuildMat r Γ (r.price*b*b) fun w => A' t w * B w :=
    squareMul ((ha.pad i (Embedding.refl _)).sub _ _) hb pos lim (by simp) hj hk
  have u := Plan.uniform (P := fun t Δ => Δ.Mat fun w => A' t w * B w)
    (fun _ _ _ h hm => hm.mono h) h
  rw [Fintype.card_fin] at u
  refine (u.weaken (chunk_cost _ _ _ hbm)).post ?_
  intro Δ _ h a c
  refine (h (i a).1 (i a).2 c).congr fun w _ => ?_
  simp only [A', Matrix.mul_apply, submatrix_apply, Prod.mk.eta, id_eq]
  exact Finset.sum_congr rfl fun j _ =>
    congrArg (· * B w j c) (pad_hit i (Embedding.refl _) _ a j)

theorem wideMul {A : X → Matrix I J F} {B : X → Matrix J K F}
    (ha : Γ.Mat A) (hb : Γ.Mat B) (pos : 0 < b) (lim : b ≤ r.limit) (hbm : b ≤ m)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ b) (hk : Fintype.card K ≤ m) :
    BuildMat r Γ (2*r.price*m*b) fun w => A w * B w :=
  (tallMul hb.tr ha.tr pos lim hbm hk hj hi).post fun _ _ h =>
    h.tr.congr (by intros; simp)

theorem longMul {A : X → Matrix I J F} {B : X → Matrix J K F}
    (ha : Γ.Mat A) (hb : Γ.Mat B) (pos : 0 < b) (lim : b ≤ r.limit) (hbm : b ≤ m)
    (hi : Fintype.card I ≤ b) (hj : Fintype.card J ≤ m) (hk : Fintype.card K ≤ b) :
    BuildMat r Γ (4*r.price*m*b) fun w => A w * B w := by
  obtain ⟨j⟩ := chunks hj pos
  let A' := fun (t : Fin (m/b+1)) w =>
    (pad (Embedding.refl _) j (A w)).submatrix id (fun a => (t,a))
  let B' := fun (t : Fin (m/b+1)) w =>
    (pad j (Embedding.refl _) (B w)).submatrix (fun a => (t,a)) id
  have h (t : Fin (m/b+1)) :
      BuildMat r Γ (r.price*b*b) fun w => A' t w * B' t w :=
    squareMul ((ha.pad (Embedding.refl _) j).sub _ _) ((hb.pad j (Embedding.refl _)).sub _ _)
      pos lim hi (by simp) hk
  have u := Plan.uniform (P := fun t Δ => Δ.Mat fun w => A' t w * B' t w)
    (fun _ _ _ h hm => hm.mono h) h
  rw [Fintype.card_fin] at u
  have cost : (m/b+1)*(r.price*b*b) + Fintype.card I * Fintype.card K * (Fintype.card (Fin (m/b+1)) * (0+1))
      ≤ 4*r.price*m*b := by
    simp only [Fintype.card_fin, Nat.zero_add, Nat.mul_one]
    have h₁ := chunk_cost r.price m b hbm
    have h₂ : Fintype.card I * Fintype.card K * (m/b+1) ≤ (m/b+1)*(r.price*b*b) := by
      rw [mul_comm (m/b+1)]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hi.trans (Nat.le_mul_of_pos_left _ r.pos)) hk)
    exact (Nat.add_le_add h₁ (h₂.trans h₁)).trans (le_of_eq (by ring))
  refine Plan.weaken (u.bind ?_) cost
  intro Δ _ h
  apply matrix
  intro a c
  refine (Build.total (n := 0) (f := fun t w => (A' t w * B' t w) a c) (r := r) (Γ := Δ)
    (fun t => (h t a c).build)).congr ?_
  intro w _
  have he := pad_product (A w) (B w) (Embedding.refl _) j (Embedding.refl _) a c
  rw [← he, Matrix.mul_apply, Fintype.sum_prod_type]
  rfl

end
end Delta
