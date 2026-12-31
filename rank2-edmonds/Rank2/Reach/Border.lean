import Rank2.OnlineLocal.Index
import Rank2.Reach.Rows
import Rank2.Merge.Many

/-! A bordered square instance. Its rank gap at zero is at most one,
and its full-rank condition at a regular point tests the transfer. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Reach
open Matrix Transfer Pencil Run Polynomial

variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix Unit (Line m) K} {B : Matrix (Line m) (Line m) K}
  {D : Matrix (Line m) Unit K} {x y : Fin m → K}
local notation "T" => Line m
open Internal

abbrev Edge (m : ℕ) := Line m ⊕ Unit
def side (m : ℕ) := m*2+1
def index (m : ℕ) : Fin (side m) ≃ Edge m :=
  OnlineLocal.border m

def block (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K) (x : Fin m → K) :=
  fromBlocks (1-B*scales x) D (A*scales x) 0

def constB (D : Matrix T Unit K) : Matrix (Edge m) (Edge m) K := fromBlocks 1 D 0 0
def up (A : Matrix Unit T K) (B : Matrix T T K) := fromRows (-B) A
def down (m : ℕ) (K : Type) [Field K] : Matrix (Line m) (Edge m) K := fromCols 1 0

abbrev Pack (m : ℕ) := Data (side m) (side m) m

def pack (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K) : Pack m K :=
  (fun i j => constB D (index m i) (index m j),
   fun l i r => up A B (index m i) (l,r),
   fun l r j => down m K (l,r) (index m j))

theorem block_eq (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K)
    (x : Fin m → K) :
    block A B D x = constB D + up A B * scales x * down m K := by
  unfold constB up down
  rw [fromRows_mul,fromRows_mul_fromCols]
  ext (i|i) (j|j) <;> simp [block,sub_eq_add_neg]

theorem indexed (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K)
    (x : Fin m → K) :
    base (pack A B D) + u (pack A B D) * scales x * Pencil.v (pack A B D) =
      (block A B D x).submatrix (index m) (index m) := by
  rw [block_eq]
  ext i j
  simp [pack,base,u,Pencil.v,Matrix.mul_apply]

theorem numeric_pack (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K)
    (x : Fin m → K) :
    numeric (pack A B D) (Support.all m) x = (block A B D x).rank := by
  rw [numeric,atPoint_formula,indexed,Matrix.rank_submatrix]
  rfl

theorem pack_map (f : K →+* F) (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K) :
    pack (A.map f) (B.map f) (D.map f) = extend f (pack A B D) := by
  apply Prod.ext
  · funext i j
    simp only [pack,extend,constB]
    cases index m i <;> cases index m j <;> simp [Matrix.one_apply,apply_ite]
  · apply Prod.ext
    · funext l i r
      simp only [pack,extend,up]
      cases index m i <;> simp
    · funext l r j
      simp only [pack,extend,down]
      cases index m j <;> simp [Matrix.one_apply,apply_ite]

theorem rank_pack (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K) :
    Pencil.rank (pack A B D) (Support.all m) =
      (block (A.map (liftHom m K)) (B.map (liftHom m K)) (D.map (liftHom m K))
        (vars m K)).rank := by
  let f := liftHom m K
  have h₁ : (base (pack A B D)).map f = base (pack (A.map f) (B.map f) (D.map f)) := by
    rw [pack_map]; rfl
  have h₂ : (u (pack A B D)).map f = u (pack (A.map f) (B.map f) (D.map f)) := by
    rw [pack_map]; rfl
  have h₃ : (Pencil.v (pack A B D)).map f = Pencil.v (pack (A.map f) (B.map f) (D.map f)) := by
    rw [pack_map]; rfl
  rw [Pencil.rank,fracRank,symbolic_formula,show liftHom m K = f from rfl,h₁,h₂,h₃,
    indexed,Matrix.rank_submatrix]
  rfl


theorem threshold (hr : regular B (scales x)) (A : Matrix Unit T K) (D : Matrix T Unit K) :
    (block A B D x).rank = m*2 ↔ A * res B (scales x) * D = 0 := by
  let U := 1 - B * scales x
  have hh : IsUnit U := hr
  have he := (Matrix.isUnit_iff_isUnit_det _).mp hh
  have h₁ := Matrix.mul_nonsing_inv U he
  have h₂ := Matrix.nonsing_inv_mul U he
  have hz : A * scales x * U⁻¹ * U = A * scales x := by rw [Matrix.mul_assoc,h₂,Matrix.mul_one]
  have ht : U * U⁻¹ * U = U := by rw [h₁,Matrix.one_mul]
  have hp : U⁻¹ * U * U⁻¹ = U⁻¹ := by rw [h₂,Matrix.one_mul]
  change (fromBlocks U D (A*scales x) 0).rank = _ ↔ _
  rw [block_residual D (A*scales x) 0 ht hp,h₁,Matrix.one_mul,hz,sub_self,sub_self,
    Matrix.rank_of_isUnit _ hh,line_size,Nat.add_eq_left,rank_zero_iff,zero_sub]
  rw [Matrix.mul_assoc A (scales x)]
  change fromBlocks (0 : Matrix T T K) (0 : Matrix T Unit K) (0 : Matrix Unit T K)
    (-(A * res B (scales x) * D)) = 0 ↔ _
  constructor
  · intro h
    apply neg_eq_zero.mp
    ext p q
    exact congrArg (fun M : Matrix (Edge m) (Edge m) K => M (.inr p) (.inr q)) h
  · intro h
    rw [h,neg_zero]
    ext (i|i) (j|j) <;> simp

theorem small_gap (A : Matrix Unit T K) (B : Matrix T T K) (D : Matrix T Unit K) :
    Stage.Close (pack A B D) (Support.all m) 0 2 := by
  have hr : (block A B D 0).rank = m*2 := (threshold (origin_regular B) _ _).mpr (by
    simp [res,scal_zero])
  rw [Stage.Close,numeric_pack,hr,rank_pack]
  apply (Matrix.rank_le_card_width _).trans
  simp

theorem silent_at_max (h : Stage.Close (pack A B D) (Support.all m) x 0)
    (hr : regular B (scales x)) (hz : A * res B (scales x) * D = 0) : Silent A B D := by
  have he := (threshold hr A D).mpr hz
  have ht := numeric_le (pack A B D) (Support.all m) x
  rw [Stage.Close,add_zero] at h
  have hc := Nat.le_antisymm h ht
  rw [rank_pack,numeric_pack,he] at hc
  exact (threshold (good B) _ _).mp hc


def charts {n p : ℕ} (a : Data n p m K) (B : Matrix T T K) (x : Fin m → K)
    (P : Matrix (Fin p) (Fin n) K) (i : Fin 2) : Merge.Base m 2 K :=
  if i = 0 then (0,B) else (x, feedback P (u a) (Pencil.v a))

theorem success {n p r : ℕ} {a : Data n p m K} {P : Matrix (Fin p) (Fin n) K}
    (he : Stage.Close a (Support.all m) x 0)
    (hp : Elim.Pivot (atPoint a (Support.all m) x) r P)
    (hy : ∀ i, Merge.Legal (charts a B x P i) y) :
    regular B (scales y) ∧ Stage.Close a (Support.all m) y 0 := by
  have eq : Merge.delta 2 x y = scales y - scales x := by
    ext i j; by_cases h : i = j <;> simp [Merge.delta,scales,h]
  have h₁ := hy 0
  have h₂ := hy 1
  have h₀ : Merge.delta 2 (0 : Fin m → K) y = scales y := by simp [Merge.delta,scales]
  change regular B (Merge.delta 2 0 y) at h₁
  rw [h₀] at h₁
  change regular (feedback P (u a) (Pencil.v a)) (Merge.delta 2 x y) at h₂
  have hg := gain hp.exact hp.reflexive (of_regular h₂)
  have ht : atPoint a (Support.all m) y =
      shift (atPoint a (Support.all m) x) (u a) (Merge.delta 2 x y) (Pencil.v a) := by
    rw [atPoint_formula,atPoint_formula,eq,shift,Matrix.mul_sub,Matrix.sub_mul]
    change base a + u a * scales y * Pencil.v a = base a + u a * scales x * Pencil.v a + _
    abel
  refine ⟨h₁,?_⟩
  rw [Stage.Close,numeric,ht,hg,add_zero]
  exact he.trans (Nat.add_le_add_left (Nat.zero_le _) _)

end Rank2.Reach
