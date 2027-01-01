import FastLDMI.TS2.Front.Basis

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Buckets
noncomputable section
namespace Front

open MM Schur
open Pulse (ref read put tab cons roll plus test test_val test_time bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le cell cell_val cell_time)
variable {V K : Type} [DecidableEq V] [Field K] [DecidableEq K]
    {n l j k m : ℕ} {L M : List V} {w : V → ℕ} {x y : V}
    {A : Matrix V (Fin n) K} {s : Seed}

variable {P Q : Picks V K n} {r : Report K m n} {e : Fin m → V}

def node (e : Fin m → V) (r : Report K m n) (i : Fin m) : Node V K n :=
  (e i,fun j => r.1 j i)

def chosen (e : Fin m → V) (r : Report K m n) :=
  ((List.finRange m).filter r.2.1.1).map (node e r)

theorem chosen_prior (L : List V) (z : Report K L.length n) :
    ((chosen L.get z).map Prod.fst).Sublist L := by
  rw [chosen,List.map_map]
  have h := (List.filter_sublist (l := List.finRange L.length) (p:=z.2.1.1)).map L.get
  rw [List.map_get_finRange] at h
  exact h

theorem mem_chosen {p : Node V K n} :
    p ∈ chosen e r ↔ ∃ i, r.2.1.1 i = true ∧ node e r i = p := by
  simp [chosen]

theorem chosen_count (t : ValidReport (A.submatrix e id) r) : (chosen e r).length ≤ n := by
  have a := ((Strip.fin m).nodup.filter r.2.1.1)
  change ((List.finRange m).filter _).Nodup at a
  have b : ((List.finRange m).filter r.2.1.1).toFinset =
      univ.filter fun i => r.2.1.1 i = true := by ext;simp
  rw [chosen,List.length_map,←List.toFinset_card_of_nodup a,b,←t.number,t.rank]
  exact (Matrix.rank_le_card_width _).trans (Fintype.card_fin _).le

theorem chosen_ok {z : Report K L.length n} (t : ValidReport (A.submatrix L.get id) z)
    (u : L.Nodup) (g : L.Pairwise fun i j => w j ≤ w i) :
    Basis w A L (chosen L.get z) := by
  refine ⟨chosen_prior ..,chosen_count t,?_,?_⟩
  · intro p h q l
    obtain ⟨i,x,rfl⟩ := mem_chosen.mp h
    obtain ⟨j,_,rfl⟩ := mem_chosen.mp l
    have r := t.inv.rows.kept (i:=i) (t.rowFlags ▸ x) j
    rw [Matrix.one_apply] at r
    change _ = if L.get i = L.get j then _ else _
    simp only [u.get_inj_iff]
    exact r
  intro q i m t'
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp m
  obtain ⟨b,y,h,z⟩ := sees_prior t.rows (i:=a) (q:=q) t'
  refine ⟨L.get b,List.mem_map.mpr ⟨_,mem_chosen.mpr ⟨b,y,rfl⟩,rfl⟩,z,?_⟩
  rcases h.eq_or_lt with rfl|h
  · exact le_rfl
  exact g.rel_get_of_lt h

end Front

end
end FastLDMI.TS2
