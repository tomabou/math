import Rank2.UniformForest.GuardMemory
import Rank2.UniformForest.Snapshot
set_option autoImplicit false
namespace Rank2.UniformForest.Interior
open Forest Forest.Circuit Online Internal.Bundle

variable {m n p d k c b t w a f₀ : ℕ} {A : Wire}
    {K : Type} [Field K] [DecidableEq K]
    {Y : Memory m p} {r : Road m} {B : Support m}
    {σ : Fin k ↪ Fin m} {T : Tree B} {e : Covers σ B}
    {U : Inner.FullTree k} {Z : Code A (Point d)}
    {q : Circuit.Reader A (Key m (Channel p) Unit)}

open Queue
open scoped Classical

namespace Protect
variable {D : Support m} {i j : Fin m} {z : Fin m → Fin 2}
    {l : Layout Y} {o : Ref Y}

open Ports
variable {a₀ : Archive Y}


noncomputable def pairs (a : Archive Y) : List a.Items :=
  (ordered Finset.univ).flatMap fun i =>
    (ordered Finset.univ).map (fun j => (⟨i,j⟩ : a.Items))

theorem pairwise (a : Archive Y) :
    (pairs a).Pairwise fun i j => a.itemKey i < a.itemKey j := by
  rw [pairs,List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    refine (pairwise_ordered _).imp ?_
    intro j k hj
    exact Nat.add_lt_add_left hj _
  refine (pairwise_ordered _).imp ?_
  intro i j h x hx y hy
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
  have hs : m*(Archive.rootID Y i+1) ≤ m*Archive.rootID Y j := Nat.mul_le_mul_left _ h
  rw [Nat.mul_succ] at hs
  have ht : Archive.rootID Y u.val < m := (atRoot Y u.val).isLt
  exact lt_of_lt_of_le (Nat.add_lt_add_left ht _) (hs.trans (Nat.le_add_right ..))

theorem ascending (a : Archive Y) : pairs a = serial a.itemKey := by
  let s : Stream a.Items := ⟨_,(pairs a).get⟩
  have hs : s.Sorted a.itemKey := by
    refine ⟨fun {_ _} h => List.pairwise_iff_get.mp (pairwise a) _ _ h,?_⟩
    rintro ⟨i,j⟩
    apply List.mem_iff_get.mp
    exact List.mem_flatMap.mpr ⟨i,by simp,List.mem_map.mpr ⟨j,by simp,rfl⟩⟩
  exact (List.ofFn_get _).symm.trans hs.serial_eq

theorem collapse {I J K : Type} (f : I → List J) (g : J → List K) (l : List I) :
    (l.flatMap f).flatMap g = l.flatMap fun i => (f i).flatMap g := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.flatMap_append,ih,List.flatMap_cons]

theorem guard_eq (a : Archive Y) :
    a.guards = Circuit.collect a.step ++
      (serial a.itemKey).flatMap (fun i => a.route i.1 i.2) := by
  rw [←ascending,pairs,collapse,Archive.guards]
  refine congrArg _ (List.flatMap_congr fun i _ => ?_)
  rw [List.flatMap_map]
  rfl

end Protect
end Rank2.UniformForest.Interior
