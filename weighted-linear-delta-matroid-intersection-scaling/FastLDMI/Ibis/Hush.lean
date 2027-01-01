import FastLDMI.Ibis.Labels

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Ibis
open Global.Finder Arms Polar Reef Crag
noncomputable section
variable {U V K : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Field K]
    {S : Slots U} {h i j k p : U} {B : Matrix U U K} {f g x y : U → K} {q : U → ℤ} {a : ℤ}
    {w : Heavy.Problem S B f h q a} {d t : Finset U}
    {L : Ledger U V K} {e z : Ink U V K} {P R Z : List (Ink U V K)}
    {pick : Ink U V K → Finset U}
variable {g₀ : Rules S B f q h k p L pick} [DecidableEq K]
variable {J A : List U} {tag : Ink U V K → U}
variable {b : Labels k Z J tag} {τ : Labels k L.entries J tag}


theorem middle (u : Z = P ++ e :: R) : e ∈ Z := by rw [u]; simp
theorem earlier (u : Z = P ++ e :: R) (m : z ∈ P) : z ∈ Z := by
  rw [u]; exact List.mem_append_left _ m

namespace Labels
include b

theorem higher (u : Z = P ++ e :: R) (n : z ∈ Z) :
    height (Z.map tag) (tag e) < height (Z.map tag) (tag z) ↔ z ∈ P := by
  rw [after (List.mem_map_of_mem (middle u)) (List.mem_map_of_mem n),
    (name (b:=b) u).2]
  have h : tag z ∈ P.map tag ↔ z ∈ P := by
    refine ⟨fun a => ?_,fun a => List.mem_map_of_mem a⟩
    obtain ⟨y,m,g⟩ := List.mem_map.mp a
    exact inject (b:=b) (earlier u m) n g ▸ m
  rw [← h,u,List.map_append]
  by_cases t : tag z ∈ P.map tag
  · rw [List.idxOf_append_of_mem t,← List.length_map (f:=tag) (as:=P),List.idxOf_lt_length_iff]
  rw [List.idxOf_append_of_notMem t,List.length_map]
  exact iff_of_false (by omega) t

theorem hush (u : Z = P ++ e :: R) :
    ¬(record k Z tag pick).higher (tag e) x ↔ Hush (act x) P := by
  constructor
  · intro a z m
    have n := earlier u m
    by_contra f
    apply a
    exact ⟨tag z,live.mpr (available (b:=b) n),(higher (b:=b) u n).mpr m,
      by rw [vec (b:=b) n]; exact f⟩
  rintro a ⟨j,v,g,n⟩
  obtain ⟨z,m,rfl⟩ := row (b:=b) (live.mp v)
  rw [vec (b:=b) m] at n
  exact n (a _ ((higher (b:=b) u m).mp g))

theorem zero (u : Z = P ++ e :: R) (q : e.name = some i) :
    Jet.through (record k Z tag pick) i x ↔ Hush (act x) P ∧ act x e = 0 := by
  rw [Jet.through,← b.preserve _ (middle u) _ q,hush (b:=b) u,vec (b:=b) (middle u)];rfl

theorem barrier : Barrier Z (record k Z tag pick) J :=
  ⟨fun _ v => (b.outside _).mpr v,fun _ _ _ u _ q _ => (zero (b:=b) u q).mp,
    fun _ _ _ u _ q x v h n => ⟨x,(zero (b:=b) u q).mpr ⟨v,h⟩,n⟩⟩

theorem rank_inj : Set.InjOn (record k Z tag pick).height ↑(record k Z tag pick).indices :=
  fun _ m _ n e => different ((b.full _).mpr (live.mp m)) ((b.full _).mpr (live.mp n)) e

end Labels

end
end FastLDMI.Ibis
