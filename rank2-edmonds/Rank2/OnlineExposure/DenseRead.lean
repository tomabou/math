import Rank2.OnlineExposure.Sequence
import Rank2.Online.Ordinal

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut 
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}


/-! The cache is constructed once from the balanced tree. All accesses
to the resulting label are direct vector indexing. -/

def cache [Numbered I] (x : Store I J) : Run (I → J) :=
  let a := Vector.ofFn (fun i => x.read ((Numbered.code (I:=I)).symm i))
  ⟨fun i => (a[Numbered.code i]).val,
    ((List.finRange (Numbered.size I)).map (fun i => a[i].work+128)).sum + 64,0⟩

theorem cache_get [Numbered I] (x : Store I J) (i : I) :
    (cache x).val i = (x.read i).val := by
  simp [cache]

theorem cache_bound [Numbered I] [Fintype I] (x : Store I J)
    (h : x.tree.depth ≤ limit N) (hn : 0 < Fintype.card I) :
    (cache x).work + 128 ≤ Fintype.card I * rate N := by
  let a := Vector.ofFn (fun i => x.read ((Numbered.code (I:=I)).symm i))
  let l := (List.finRange (Numbered.size I)).map (fun i => a[i].work+128)
  have he : l.length = Fintype.card I := by
    simp [l,Numbered.size_card]
  have ht := List.sum_le_length_nsmul l (rate N - 192) (by
    intro w hw
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hw
    simp [a]
    have := (x.read_cost ((Numbered.code (I:=I)).symm i)).1
    unfold rate limit at *
    omega)
  rw [he,smul_eq_mul] at ht
  change l.sum+64+128 ≤ _
  have hi : 192 ≤ rate N := le_trans (by decide) (rate_large N)
  have hd := Nat.le_mul_of_pos_left 192 hn
  rw [← Nat.sub_add_cancel hi,Nat.mul_add]
  omega

@[macro_inline] def Reader.vector [Fintype I] [DecidableEq I] [Numbered I]
    {r : Route (Addr J) J} (j : J) (he : ∀ {K : Type} (t : J), r.value (K:=K) t = t)
    (hf : 1 ≤ r.fee 2) (hi : 0 < Fintype.card I) :
    Reader (r.vector I j he) where
  get := cache
  ok := by
    intro K N x y hx
    refine ⟨funext (fun i => (cache_get x i).trans (hx.2 i).addr),rfl,?_⟩
    exact (cache_bound x hx.1 hi).trans (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ hf))

end Rank2.OnlineExposure
