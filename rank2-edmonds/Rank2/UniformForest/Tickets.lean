import Rank2.UniformForest.Stream

/-! The precise sequence of target coefficients, including two
consecutive items on each member of a recorded tree. -/
set_option autoImplicit false
namespace Rank2.UniformForest
open UniformDense (Post Same tick pass fill fillW fill_ok)
variable {α β : Type} {n m p q k t w b u : ℕ}


open Forest Online Circuit
namespace Queue
open Forest OnlineLocal

variable {A : Wire} {c : ℕ} {Y : Memory m p} {D : Sheet m}
    {K : Type} [Field K] [DecidableEq K] {h : K → ℕ}

variable {B W E : Support m} {i j : Fin m} {r : Road m}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}
    {u : Code A (Forecast.Rows m)} {z : Sample A m (Fin p)}


def names (r : Road m) : Stream (Fin m) := ⟨_,r.point⟩

theorem listed (hr : r.Fits B) :
    (names r).items = ordered (Finset.univ.filter fun i => B i) := by
  have hs : StrictMono r.point := r.valid.increasing r.bucket
  have hp : (names r).items.Pairwise Online.Address.before := by
    rw [Stream.items,List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn,List.getElem_ofFn]
    exact (hs (show (⟨i,_⟩ : Fin r.size) < ⟨j,_⟩ from hij)).le
  apply List.Perm.eq_of_pairwise' hp ((pairwise_ordered _).imp (fun h => h.le))
  refine List.perm_ext_iff_of_nodup (List.nodup_ofFn.mpr hs.injective)
    (nodup_ordered _) |>.mpr ?_
  intro i
  simp only [List.mem_ofFn,mem_ordered,Finset.mem_filter,
    Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,rfl⟩
    exact (hr _).mp (r.valid.belongs _ _).1
  · intro hi
    exact r.valid.occurrence r.bucket ((hr i).mpr hi)

def base (r : Road m) (g : Fin m → Fin m) (a : Fin p) : Stream (Target m (Fin p)) :=
  (names r).twice (fun i => ⟨i,i,a,.direct⟩) (fun i => ⟨g i,i,a,.mixed⟩)

theorem enumerated {g : Fin m → Fin m} {T : Tree B}
    (hr : r.Fits B) (hg : ∀ i, B i = true → g i = T.parent i) (a : Fin p) :
    (base r g a).items = Target.basic T a := by
  rw [base,Stream.items_twice,listed hr,Target.basic]
  refine List.flatMap_congr ?_
  intro i hi
  rw [hg i (Finset.mem_filter.mp (mem_ordered.mp hi)).2]

end Queue
end Rank2.UniformForest
