import Rank2.Internal.Embed
import Rank2.Internal.Alignment

/-! Fixed-width restrictions, including the three slots for a short
obstruction. A repeated site simply adds its displacements. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bundle
open Pencil Transfer
open scoped Matrix

variable {m k d : ℕ} {K I J : Type} [Field K] {s : Support m}
    {a : Left m K} {B : Mid m K} {b : Right m K} {u : Fin m → K}
    {σ : Fin k → Fin m} {v : Fin k → K}

def atLine (σ : Fin k → Fin m) (q : Line k) : Line m := (σ q.1,q.2)

def pick (σ : Fin k → Fin m) : Matrix (Line m) (Line k) K :=
  (1 : Mid m K).submatrix id (atLine σ)

def subL (σ : Fin k → Fin m) (a : Left m K) : Left k K :=
  a.submatrix id (atLine σ)

def subB (σ : Fin k → Fin m) (B : Mid m K) : Mid k K :=
  B.submatrix (atLine σ) (atLine σ)

def subR (σ : Fin k → Fin m) (b : Right m K) : Right k K :=
  b.submatrix (atLine σ) id

def extend (σ : Fin k → Fin m) (v : Fin k → K) : Fin m → K :=
  fun i => ∑ j, if σ j = i then v j else 0

def Covers (σ : Fin k → Fin m) (s : Support m) : Prop :=
  ∀ i, s i = true ↔ ∃ j, σ j = i

theorem mul_pick (σ : Fin k → Fin m) (A : Matrix I (Line m) K) :
    A * pick σ = A.submatrix id (atLine σ) := by
  ext i j
  simp [Matrix.mul_apply,pick,Matrix.one_apply,mul_ite]

theorem pick_mul (σ : Fin k → Fin m) (A : Matrix (Line m) J K) :
    (pick σ)ᵀ * A = A.submatrix (atLine σ) id := by
  ext i j
  simp [Matrix.mul_apply,pick,Matrix.one_apply,ite_mul]

theorem pick_sub (σ : Fin k → Fin m) (B : Mid m K) :
    (pick σ)ᵀ * B * pick σ = subB σ B := by
  rw [pick_mul,mul_pick]; rfl

theorem scale_extend (σ : Fin k → Fin m) (v : Fin k → K) :
    scales (extend σ v) = pick σ * scales v * (pick σ)ᵀ := by
  ext ⟨p,i⟩ ⟨q,j⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [scales,Matrix.diagonal_apply,Prod.mk.injEq,extend,
    Matrix.transpose_apply,Matrix.mul_diagonal,pick,Matrix.submatrix_apply,
    id_eq,atLine,Matrix.one_apply,Fin.sum_univ_two,ite_mul,mul_ite,one_mul,mul_one,
    zero_mul,mul_zero]
  split
  · next he =>
      obtain ⟨rfl,rfl⟩ := he
      apply Finset.sum_congr rfl
      intro l _
      fin_cases i <;> by_cases h : σ l = p <;> simp [h,Ne.symm,eq_comm]
  · next he =>
      symm
      apply Finset.sum_eq_zero
      intro l _
      split_ifs <;> simp_all

theorem regular_iff (σ : Fin k → Fin m) (B : Mid m K) (v : Fin k → K) :
    regular B (scales (extend σ v)) ↔ regular (subB σ B) (scales v) := by
  rw [scale_extend,restrict_regular,pick_sub]

theorem witness_iff (σ : Fin k → Fin m) (v : Fin k → K) :
    Witness a B b (extend σ v) ↔ Witness (subL σ a) (subB σ B) (subR σ b) v := by
  simp only [Witness,regular_iff]
  apply and_congr_right
  intro hr
  have he := of_regular hr
  rw [← pick_sub] at he
  rw [scale_extend,restrict_transfer _ he,pick_sub,mul_pick,pick_mul]
  rfl

theorem Covers.on (h : Covers σ s) (v : Fin k → K) : Supported s (extend σ v) := by
  intro i hi
  apply Finset.sum_eq_zero
  intro j _
  have hn : σ j ≠ i := fun e => by simpa [hi] using (h i).mpr ⟨j,e⟩
  simp [hn]

theorem Covers.exists [Nonempty (Fin k)] (h : Covers σ s) (hu : Supported s u) :
    ∃ v, extend σ v = u := by
  classical
  choose! p hp using (fun i hi => (h i).mp hi)
  refine ⟨fun j => if p (σ j) = j then u (σ j) else 0,?_⟩
  funext i
  rw [extend]
  cases he : s i
  · rw [hu _ he]
    apply Finset.sum_eq_zero
    intro j _
    have hn : σ j ≠ i := fun e => by simpa [he] using (h i).mpr ⟨j,e⟩
    simp [hn]
  · rw [Finset.sum_eq_single (p i)]
    · simp [hp i he]
    · intro j _ hj
      by_cases e : σ j = i
      · simp [e,Ne.symm hj]
      · simp [e]
    · simp

theorem Covers.grid [Nonempty (Fin k)] (h : Covers σ s) {t : Fin m → K}
    (hv : ¬ Vanishes a B b s t) {z : Fin d → K} (hz : Function.Injective z) (hd : 5 < d) :
    ∃ c : Fin k → Fin d, Witness (subL σ a) (subB σ B) (subR σ b) (z ∘ c) := by
  obtain ⟨c,hc⟩ := witness_grid hv hz hd
  obtain ⟨v,he⟩ := h.exists (deltaPoint_supported s t (z ∘ c))
  rw [← he,witness_iff] at hc
  have hw := witness_grid (hc.not_vanishes (s := Support.all k) (by simp [Supported,Support.all]) 0)
    hz hd
  simpa only [Bridge.delta_zero] using hw

theorem sub_single (σ : Fin k → Fin m) (i : Fin k) :
    Single (subL σ a) (subB σ B) (subR σ b) i ↔ Single a B b (σ i) :=
  ⟨fun h => ⟨h.first,h.second⟩,fun h => ⟨h.first,h.second⟩⟩

theorem sub_pair (σ : Fin k → Fin m) (i j : Fin k) :
    Pair (subL σ a) (subB σ B) (subR σ b) i j ↔ Pair a B b (σ i) (σ j) :=
  ⟨fun h => ⟨h.ij,h.iij,h.ijj,h.iijj⟩,fun h => ⟨h.ij,h.iij,h.ijj,h.iijj⟩⟩

theorem Covers.local_iff (h : Covers σ s) :
    Local (subL σ a) (subB σ B) (subR σ b) (Support.all k) ↔ Local a B b s := by
  constructor
  · intro hl
    constructor
    · intro i hi
      obtain ⟨p,rfl⟩ := (h i).mp hi
      exact (sub_single σ p).mp (hl.single _ rfl)
    · intro i j _ hi hj
      obtain ⟨p,rfl⟩ := (h i).mp hi
      obtain ⟨q,rfl⟩ := (h j).mp hj
      exact (sub_pair σ p q).mp (hl.two rfl rfl)
  · have hi (j) : s (σ j) = true := (h _).mpr ⟨_,rfl⟩
    exact fun hl => ⟨fun p _ => (sub_single σ p).mpr (hl.single _ (hi _)),
      fun p q _ _ _ => (sub_pair σ p q).mpr (hl.two (hi _) (hi _))⟩

def triple (r i j : Fin m) : Fin 3 → Fin m := ![r,i,j]

theorem triple_cover (r i j : Fin m) :
    Covers (triple r i j) (Bridge.trio r i j) := by
  intro l
  rw [Bridge.mem_trio]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  · rintro ⟨p,rfl⟩
    fin_cases p
    · exact Or.inl rfl
    · exact Or.inr (.inl rfl)
    · exact Or.inr (.inr rfl)

end Rank2.Internal.Bundle
