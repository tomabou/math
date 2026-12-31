import Rank2.OnlineCache.Logical

/-! Merge the retained and requested tables by the presence bit of
each column. Each result cell requires exactly two array reads. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Code Run
variable [Fintype I] [DecidableEq J] {e f : Finset J}

abbrev Mixed (I : Type) (e f : Finset J) :=
  Both (Mat I e) (Mat I ↥(f \ e : Finset J))

noncomputable def issue (I : Type) [Fintype I] (e f : Finset J) (i : I) (j : f) :
    Code (Mixed I e f) Scalar :=
  if h : j.val ∈ e then Code.get .fst i ⟨j.val,h⟩
  else Code.get .snd i ⟨j.val,Finset.mem_sdiff.mpr ⟨j.property,h⟩⟩

noncomputable def unite (I : Type) [Fintype I] (e f : Finset J) :
    Code (Mixed I e f) (Mat I f) := Code.matrix (issue I e f)

variable {K : Type} [Field K] [DecidableEq K]

theorem unite_ok (N : Matrix I J K) (e f : Finset J) (h : K → ℕ) :
    Meets ((unite I e f).run h (N.submatrix id Subtype.val,N.submatrix id Subtype.val))
      (N.submatrix id Subtype.val) (matCost (Fintype.card I) f.card 4) 0 := by
  unfold unite
  rw [← Fintype.card_coe f]
  refine Code.tab_meets (w:=Fintype.card f*(4+2)) ?_
  intro i
  refine Code.tab_meets (w:=4) ?_
  intro j
  unfold issue
  split <;> exact ⟨rfl,le_rfl,le_rfl⟩

noncomputable def delivered (old : Code A (Mat I e))
    (missing : Code A (Mat I ↥(f \ e : Finset J))) :
    Code A (Mat I f) := .seq (.pair old missing) (unite I e f)

variable {U : Type} [Fintype U] [Fintype T] [Fintype J] {y : A K}
  {N : Matrix I J K} {old : Code A (Mat I e)}
  {missing : Code A (Mat I ↥(f \ e : Finset J))}

theorem delivered_ok (x z : U → J) (r s : T → J)
    (hi : Fintype.card U ≤ w) (ht : Fintype.card T ≤ w) (hj : Fintype.card J ≤ w)
    (k : K → ℕ) (ha : Meets (old.run k y) (N.submatrix id Subtype.val) a b)
    (hb : Meets (missing.run k y) (N.submatrix id Subtype.val) c d) :
    Meets ((prefetch x z r s (delivered (f:=f) old missing)).run k y)
      (N.submatrix id Subtype.val)
      (35*w+(a+c+matCost (Fintype.card I) f.card 4)) (max b d) := by
  have hc := seq_meets (pair_meets ha hb) (unite_ok N e f k)
  rw [prefetch_eq]
  exact ⟨hc.1,Nat.add_le_add (meter_small hi ht hj) hc.2.1,
    hc.2.2.trans (max_le le_rfl (Nat.zero_le _))⟩

end Rank2.OnlineCache
