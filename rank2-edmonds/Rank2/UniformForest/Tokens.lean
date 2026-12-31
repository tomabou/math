import Rank2.UniformForest.Priority
import Rank2.UniformForest.RootSweep
import Rank2.Online.Sort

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


open PairScan

variable {T : Forest.Tree B} {L : Lead m (Fin p)} {G : Guide m (Fin p)}
    {f g : Bank A Unit (Line m)} {a : Sample A m (Option (Fin p))}

variable {I J : Type} {iOrder : I → ℕ} {jOrder : J → ℕ}

variable {s : Sight A Y} {l : Layout Y} {o : Ref Y}
    {e : I → Line m} {d : ℕ}

variable {z₁ : Bank A (Line m) I} {a₁ : Bank A (Line m) Unit}
    {P : Shelf A m}

variable {O : Memory m p} {U : Finset Y.nodes}
    {H : Tracks O Y} {book : Archive O} {W₀ : Archive.Advice book H}
    {R : Y.nodes → Shelf A m}

open QueueOrder
namespace Layout

abbrev Token (m : ℕ) := Fin (m+1) × Fin m

@[macro_inline] def token (v : Layout Y) (i : Fin m) : Token m :=
  (⟨min (v.grouped.count i) m,Nat.lt_succ_of_le (min_le_right _ _)⟩,i)

theorem token_at (v : Layout Y) (i : Y.nodes) :
    v.token (atRoot Y i) = ticket Y i := by
  let o : Ref Y := Ref.point (atRoot Y i) i rfl
  have hz : v.grouped.count (atRoot Y i) = count (Y.forest.set i) :=
    (v.fits o).card.trans (congrArg (fun j => count (Y.forest.set j)) (Ref.idx_point ..))
  refine Prod.ext (Fin.ext ?_) rfl
  exact (congrArg (fun n => min n m) hz).trans (min_eq_left (Charge.count_le _))

@[macro_inline] def bag (v : Layout Y) :=
  ((List.finRange m).filter v.occupied).map v.token

theorem faithful (Y : Memory m p) : Function.Injective (ticket Y) :=
  fun _ _ h => distinct_roots Y (congrArg Prod.snd h)

theorem bagPerm (v : Layout Y) :
    v.bag.Perm ((seats Y).map (ticket Y)) := by
  have ht : Function.Injective v.token := fun _ _ h => congrArg Prod.snd h
  refine (List.perm_ext_iff_of_nodup
    (List.Nodup.map ht ((List.nodup_finRange m).filter v.occupied))
    (List.Nodup.map (faithful Y) (@Online.nodup_ordered _ (orderKey Y) Finset.univ))).mpr ?_
  intro a
  simp only [bag,List.mem_map,List.mem_filter,List.mem_finRange,Online.mem_ordered,Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    obtain ⟨j,hj⟩ := (v.occupied_iff i).mp hi
    exact ⟨j,(v.token_at j).symm.trans (congrArg v.token hj)⟩
  rintro ⟨j,rfl⟩
  exact ⟨atRoot Y j,v.here _,v.token_at _⟩

theorem sorted_tokens (v : Layout Y) :
    (sortRun v.bag).val = (seats Y).map (ticket Y) := by
  obtain ⟨ht,hu,_⟩ := sortRun_ok v.bag
  refine (ht.trans v.bagPerm).eq_of_pairwise' hu ?_
  rw [List.pairwise_map]
  exact (@Online.pairwise_ordered _ (orderKey Y) Finset.univ).imp fun h => h.le

theorem nb (v : Layout Y) : v.bag.length ≤ m := by
  rw [v.bagPerm.length_eq,List.length_map,length_seats]
  exact Y.cover.bound.trans (Charge.count_le _)

theorem member (v : Layout Y) (a : Token m)
    (ha : a ∈ (sortRun v.bag).val) : v.occupied a.2 = true := by
  rw [v.sorted_tokens] at ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact v.here j
end Layout
end Queue
end Rank2.UniformForest
