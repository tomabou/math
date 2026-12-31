import Rank2.UniformPre.Rank

/-! When one original side is empty, do not feed a gratuitously large
dimension to elimination. The zero core gives a constant rank 2m,
which is precisely the offset needed in the shift identity. -/
set_option autoImplicit false
namespace Rank2.UniformPre
open UniformMM
open UniformDense (tick pass fill fillW fill_ok fill_same Post Same)
variable {K I J T : Type} [Field K] {g : Gauge K}
    {n p m q h w N b c r H G C d : ℕ} {D s : ℝ} {B : Config}
open Compress Pencil

def blank (h : K → ℕ) (m : ℕ) : Run (ℕ × Storage K m) :=
  pass (table fun _ _ => UniformDense.zero h) fun z =>
    .step (0,⟨z,z,z⟩) 9

def blankW (m : ℕ) := tableW (track m) (track m) 2+4+9

theorem blank_same (h h' : K → ℕ) (m : ℕ) : Same (blank h m) (blank h' m) := by
  unfold blank
  apply Same.pass (table_same _) (fun _ => Same.refl _)
  exact fun _ _ => ⟨rfl,rfl⟩

theorem blank_ok (g : Gauge K) (a : Data n p m K) (he : n=0 ∨ p=0) :
    Post (blank (height g) m) (blankW m) 2 (Reduction g 2 a) := by
  have ht : Post (table fun _ _ => UniformDense.zero (height g)) (tableW (track m) (track m) 2)
      2 (Shows g 2 (stripe m) (stripe m) 0) :=
    table_ok (fun _ _ => ⟨⟨rfl,height_zero g⟩,le_rfl,height_zero g⟩)
  unfold blank blankW
  apply link ht le_rfl
  intro x hx
  refine ⟨⟨?_,?_,?_⟩,le_rfl,Nat.zero_le _⟩
  · have hz : base a=0 := by
      ext i j
      have := i.isLt
      have := j.isLt
      omega
    rw [hz,Matrix.rank_zero]
    rfl
  · change Universal (base a) (u a) (v a) 0 (decoded ⟨x,x,x⟩)
    intro L _ f X
    have hz : (base a).map f + (u a).map f * X * (v a).map f = 0 := by
      ext i j
      have := i.isLt
      have := j.isLt
      omega
    rw [hz,Matrix.rank_zero]
    simp only [decoded,Core.map,Core.value,hx.eq,Matrix.map_zero _ (map_zero f),
      Matrix.zero_mul,neg_zero,add_zero,zero_add]
    rw [swap_rank,block_rank_zero,Matrix.rank_one]
  change (decoded (Storage.mk x x x)).Small g 2
  have h₀ : Small g 2 (view (stripe m) (stripe m) x) := by rw [hx.eq];exact hx.low
  exact ⟨h₀,h₀,h₀⟩

end Rank2.UniformPre
