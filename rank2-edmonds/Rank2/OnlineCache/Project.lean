import Rank2.UniformForest.InspectLink
import Rank2.OnlineBristle.Projection

/-! Pivot and terminal reads from the primary caches. Only two
raw columns can be consulted. The proof of membership in the cache
is erased, and no membership scan is performed by the program. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest Forest.Epoch UniformForest UniformForest.Queue
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open OnlineBristle

variable {D : Sheet m} {y : Code A (Forecast.Rows m)} {q : Bank A I (Line m)}

/-- A specialization of the projection to its two possible columns. -/
@[macro_inline] def pairEC (D : Sheet m) (hD : Describes D Y) (i : I) (j : Line m)
    (openAt : ∀ v, v = j ∨ v = Meso.Cache.rep Y j → EC (q i v) c 0)
    (hy : EC y c a) (hc : b+a+2 ≤ c) :
    EC (Forecast.project Y.cover q y i j) c 0 := by
  rw [← gate_eq hD]
  if z : on D j.1 then
    let r := D.read (Queue.root D j.1)
    let k := r.pivot
    rw [gate,ite_eq_left z]
    dsimp only
    if z' : r.selected then
      rw [ite_eq_left z']
      have hk : k = Meso.Cache.rep Y j := by
        rw [← representative_eq hD, representative,ite_eq_left z]
        dsimp only
        exact (ite_eq_left z').symm
      let u := (hy.atIdx k.1 (by omega)).atIdx k.2 (by omega)
      let v := (hy.atIdx j.1 (by omega)).atIdx j.2 (by omega)
      let s := (openAt k (.inr hk)).divide u (by omega)
      exact (openAt j (.inl rfl)).sub (s.mul v (by omega)) (by omega)
    else
      rw [ite_eq_right z']
      exact openAt j (.inl rfl)
  else
    rw [gate,ite_eq_right z]
    exact EC.lit false (by omega)

variable [Fintype I] [Fintype J] {e : I → Line m} {r : I → Fin p}

@[macro_inline] def projected {v : Code A (Mat J ↥(Cup.main Y e))}
    (z : Layout Y) (f : I → Line m) (hf : ∀ j, f j = e j)
    (u : EC v c b) (hy : EC y c a) (hc : b+a+2 ≤ c)
    (i : J) (j : I) :
    EC (Cup.projected Y e v y i j) c 0 := by
  unfold Cup.projected
  rw [← hf j]
  refine pairEC z.physical z.valid i (f j) ?_ hy hc
  intro k hk
  have hj : f j ∈ Cup.cols e := by
    rw [hf]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hm : k ∈ Cup.main Y e := by
    rcases hk with rfl|rfl
    · exact Meso.Cache.direct Y hj
    exact Meso.Cache.extra Y hj
  rw [Cup.raw,dite_eq_left hm]
  exact (u.read (EC.addr i (by omega)) (by omega)).read
    (EC.addr (⟨k,hm⟩ : ↥(Cup.main Y e)) (by omega)) (by omega)

@[macro_inline] def lookup {v : Code A (Cup.Terminal m r)}
    (f : I → Fin p) (hf : ∀ j, f j = r j)
    (u : EC v c b) (hc : b+1 ≤ c) (i : Line m) (j : I) :
    EC (Cup.lookup r v i j) c 0 := by
  have hm : f j ∈ Cup.cols r := hf j ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have he : (⟨f j,hm⟩ : ↥(Cup.cols r)) =
      ⟨r j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := Subtype.ext (hf j)
  unfold Cup.lookup Code.get
  rw [← he]
  exact (u.read (EC.addr i (by omega)) (by omega)).read
    (EC.addr (⟨f j,hm⟩ : ↥(Cup.cols r)) (by omega)) (by omega)

end Rank2.OnlineCache
