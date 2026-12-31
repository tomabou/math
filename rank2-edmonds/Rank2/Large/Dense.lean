import Rank2.Large.Order
import Rank2.Large.Registry
import Rank2.Large.Gather
import Rank2.Forest.Scalar

/-! Explicit residual update for short wide matrices and for local
elimination. The same program supports restricting pivot choice to
an injective set of rows. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large

open Matrix Submodule Finset

variable {E I K : Type} [Field K] [DecidableEq K]
    [Fintype E] [Online.Address E] [Fintype I] [Online.Address I] [DecidableEq E] [DecidableEq I]
    {g : Gauge K} {N b : ℕ} {A : Matrix E I K} {J F : Finset E}
    {S : Finset I} {P : Matrix E E K}

omit [Fintype E] [Fintype I] [DecidableEq I] [DecidableEq E] [DecidableEq K] [Online.Address E] [Online.Address I] in
theorem generated_space (ha : Small g b A) (S : Finset I) : Generated g b (space A S) := by
  refine ⟨A.col '' (S : Set I),rfl,?_⟩
  rintro _ ⟨j,_,rfl⟩ i
  exact ha i j

namespace Dense
open Run Code Forest Residual

def test (x : I) (j : E) : Code (Mat E I) Flag :=
  Tests.neg (.isZero (get .arg j x))

def rotate (x : I) (j : E) : Code (Mat E I) (Mat E I) :=
  matrix fun i y => .sub (get .arg i y)
    (.mul (.divide (get .arg i x) (get .arg j x)) (get .arg j y))

def step (F J : Finset E) (x : I) : Flow (Mat E I) (Mat E I) (Finset E) :=
  (Flow.seekAll (test x) (Online.ordered F)).bind fun
    | none => .ret J
    | some j => .exec (rotate x j) (insert j J)

def cost (e i : ℕ) := e * (i * 22 + 15)
def peak (N b : ℕ) := 4 * scalarH N b + 7

omit [Fintype I] [DecidableEq I] [DecidableEq E] [DecidableEq K] [Online.Address E] [Online.Address I] in
theorem equation (P : Matrix E E K) (A : Matrix E I K) (x : I) (j i : E) (y : I) :
    (revise P (A.col x) j * A) i y =
      (P*A) i y - (P*A) i x / (P*A) j x * (P*A) j y := by
  rw [layout,← col_mul_eq_mulVec_col,Matrix.add_apply,Matrix.vecMulVec_apply]
  simp only [into,Pi.smul_apply,smul_eq_mul,col,row,Matrix.transpose_apply,div_eq_mul_inv]
  ring

omit [DecidableEq I] [DecidableEq E] [Online.Address E] [Online.Address I] in
theorem rotate_ok (hv : Small g (scalarH N b) (P*A)) (x : I) (j : E) :
    Reads g (rotate x j) (P*A) (revise P (A.col x) j * A)
      (matCost (Fintype.card E) (Fintype.card I) 20) (peak N b) := by
  apply matrix_meets
  have h₀ : Reads g Code.arg (P*A) (P*A) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hr (i : E) (y : I) : Gives g (get Code.arg i y) (P*A) ((P*A) i y) 4 (scalarH N b) :=
    ⟨(get_meets i y h₀).weaken le_rfl (Nat.zero_le _),hv i y⟩
  intro i y
  rw [equation]
  have hs := (hr i y).sub (((hr i x).divide (hr j x)).mul (hr j y))
  exact hs.meets.weaken (by decide) (by unfold peak; omega)

omit [Online.Address I] in
theorem step_ok (ha : Small g b A) (he : Fintype.card E ≤ N)
    (hi : Fintype.card I ≤ N) (hp : Chart P J (space A S))
    (x : I) (hf : Seen F (space A (insert x S))) :
    ∃ J' P', J ⊆ J' ∧ J' ⊆ J ∪ F ∧ Chart P' J' (space A (insert x S)) ∧
      Flow.Holds (step F J x) (height g) (P*A) (P'*A) J'
        (cost (Fintype.card E) (Fintype.card I)) (peak N b) := by
  have h₀ : Reads g Code.arg (P*A) (P*A) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht (j : E) :
      Tests (test x j) (height g) (P*A) ((P *ᵥ A.col x) j ≠ 0) 7 0 := by
    rw [← Matrix.col_mul_eq_mulVec_col]
    exact (Tests.zero (get_meets j x h₀)).not
  obtain ⟨r,hr,hw⟩ := Flow.seekAll_spec ht (Online.ordered F)
  simp only [Online.mem_ordered,Online.length_ordered] at hr hw
  have hF := card_le_univ F
  rw [space_insert] at hf ⊢
  unfold step
  cases r with
  | none =>
    have h₁ : A.col x ∈ space A S ⊔ K ∙ A.col x := mem_sup_right (mem_span_singleton_self _)
    have h₂ := hp.closed (show space A S ≤ space A S ⊔ K ∙ A.col x from le_sup_left) _ h₁
    have hz := hf _ h₂ (fun j hj => by by_contra hn; exact hr j ⟨hj,hn⟩)
    refine ⟨J,P,fun _ h => h,subset_union_left,hp.unchanged hz,?_⟩
    exact Flow.Holds.weaken (Flow.Holds.bind hw (Flow.ret_spec _ _ _))
      (by unfold cost; simp only [Nat.mul_add]; omega) (Nat.zero_le _)
  | some j =>
    have hh := (hp.small (generated_space ha S) he).mul ha he he hi
    have hu := rotate_ok hh x j
    refine ⟨insert j J,_,subset_insert ..,insert_subset (mem_union_right _ hr.1)
      subset_union_left,hp.step hr.2,?_⟩
    exact Flow.Holds.weaken (Flow.Holds.bind hw (Flow.exec_spec hu _))
      (by unfold cost matCost; simp only [Nat.mul_add,← Nat.mul_assoc]; omega) (by omega)

def run (F : Finset E) : List I → Finset E → Flow (Mat E I) (Mat E I) (Finset E)
  | [],J => .ret J
  | x::l,J => (step F J x).bind fun J' => run F l J'

omit [Online.Address I] in
theorem run_ok (ha : Small g b A) (he : Fintype.card E ≤ N)
    (hi : Fintype.card I ≤ N) (hp : Chart P J (space A S))
    (l : List I) (hf : Seen F (space A (S ∪ l.toFinset))) :
    ∃ J' P', J ⊆ J' ∧ J' ⊆ J ∪ F ∧ Chart P' J' (space A (S ∪ l.toFinset)) ∧
      Flow.Holds (run F l J) (height g) (P*A) (P'*A) J'
        (l.length*cost (Fintype.card E) (Fintype.card I)) (peak N b) := by
  induction l generalizing S P J with
  | nil =>
    refine ⟨J,P,fun _ h => h,subset_union_left,by simpa using hp,?_⟩
    rw [run]
    exact Flow.Holds.weaken (Flow.ret_spec _ _ _) (Nat.zero_le _) (Nat.zero_le _)
  | cons x l ih =>
    have hx : S ∪ (x::l).toFinset = insert x S ∪ l.toFinset := by ext; simp
    rw [hx] at hf ⊢
    obtain ⟨J₁,P₁,ha₁,hb₁,h₁,hw₁⟩ := step_ok ha he hi hp x
      (hf.smaller (space_mono _ subset_union_left))
    obtain ⟨J₂,P₂,ha₂,hb₂,h₂,hw₂⟩ := ih h₁ hf
    rw [run,List.length_cons,Nat.succ_mul]
    exact ⟨J₂,P₂,ha₁.trans ha₂,hb₂.trans (union_subset hb₁ subset_union_right),h₂,
      Flow.Holds.weaken (Flow.Holds.bind hw₁ hw₂) (by omega) (by omega)⟩

theorem all_ok (ha : Small g b A) (he : Fintype.card E ≤ N)
    (hi : Fintype.card I ≤ N) (hp : Chart P J (space A S)) {D : Finset I} (hs : S ⊆ D) :
    ∃ J' P', J ⊆ J' ∧ Chart P' J' (space A D) ∧
      Flow.Holds (run univ (Flow.orderedPart (D \ S)) J) (height g) (P*A) (P'*A) J'
        ((D.card-S.card)*cost (Fintype.card E) (Fintype.card I)) (peak N b) := by
  obtain ⟨J',P',h₁,_,h₂,h₃⟩ := run_ok ha he hi hp (Flow.orderedPart (D \ S)) (seen_all _)
  rw [Flow.orderedPart_finset,union_sdiff_of_subset hs] at h₂
  rw [Flow.orderedPart_length,card_sdiff_of_subset hs] at h₃
  exact ⟨_,_,h₁,h₂,h₃⟩

end Dense
end Rank2.Large
