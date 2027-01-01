import FastLDMI.Ibis.Hush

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


namespace Labels
include b

theorem free (c : Useful (fun _ => True) act Z) :
    Free (record k Z tag pick).vector (record k Z tag pick).indices := by
  intro y
  obtain ⟨x,a⟩ := impose c (Z.map (y ∘ tag)) (by simp)
  refine ⟨x,fun i s => ?_⟩
  obtain ⟨e,m,rfl⟩ := row (b:=b) (live.mp s)
  rw [vec (b:=b) m,dotProduct_comm]
  exact List.map_inj_left.mp a _ m

theorem packed (m : i ∈ (record k Z tag pick).indices) (n : ℕ) (z : 0 < n)
    (l : n < (record k Z tag pick).height i) :
    ∃ j ∈ (record k Z tag pick).indices, (record k Z tag pick).height j = n := by
  obtain ⟨j,g,r⟩ := levels b.nd n z (l.le.trans (Nat.sub_le _ _))
  exact ⟨j,live.mpr ((b.full _).mp g),r⟩

end Labels

include w g₀ τ
theorem correct : (record k L.entries tag pick).Correct k S B f := by
  refine ⟨by simp,fun i m => height_pos ((τ.full _).mpr (live.mp m)),
    fun _ m => Labels.packed (b:=τ) m, Labels.free (b:=τ) g₀.useful,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i m j n
    exact (n (by rw [w.all];simp)).elim
  · intro i m
    obtain ⟨e,v,rfl⟩ := Labels.row (b:=τ) (live.mp m)
    rw [Labels.vec (b:=τ) v]
    exact Rules.orth (g₀:=g₀) _ v
  · intro i m
    obtain ⟨e,v,rfl⟩ := Labels.row (b:=τ) (live.mp m)
    rw [Labels.chosen (b:=τ) v]
    exact (Rules.proper (g₀:=g₀) v).1
  · intro i m
    obtain ⟨e,v,rfl⟩ := Labels.row (b:=τ) (live.mp m)
    rw [Labels.chosen (b:=τ) v]
    exact (Rules.proper (g₀:=g₀) v).2
  · intro d m y g
    obtain ⟨e,v⟩ := First.exists (fun z => g₀.silent _ z d m g)
    exact ⟨tag e,live.mpr (Labels.available (b:=τ) v.mem),by
      rw [Labels.vec (b:=τ) v.mem];exact v.ne⟩
  · intro i m y g
    obtain ⟨e,v,rfl⟩ := Labels.row (b:=τ) (live.mp m)
    obtain ⟨P,R,u⟩ := List.mem_iff_append.mp v
    rw [Labels.vec (b:=τ) v,Labels.chosen (b:=τ) v]
    exact Rules.leading (w:=w) (g₀:=g₀) u ((Labels.hush (b:=τ) u).mp g)
  intro i m d n r l y t
  obtain ⟨e,v,rfl⟩ := Labels.row (b:=τ) (live.mp m)
  obtain ⟨P,R,u⟩ := List.mem_iff_append.mp v
  rw [Labels.chosen (b:=τ) v] at l r
  by_contra f
  exact l (Rules.strict (w:=w) (g₀:=g₀) u ((Labels.hush (b:=τ) u).mp f) n r t)

end
end FastLDMI.Ibis
