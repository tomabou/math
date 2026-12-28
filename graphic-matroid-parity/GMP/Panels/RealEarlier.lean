import GMP.Panels.RealFixed
import GMP.Panels.RealChief

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

variable {bits : Array Bool} {us vs : List (Row n m)}

theorem score_earlier (permission : P.Permission) (live : P.on r) (high : 3 ≤ (h.word r).kind)
    (active : P.peers r = (us ++ r :: vs).toFinset)
    (fresh : r ∉ us.toFinset)
    (later : ∀ w ∈ vs, h.keyOrder (h.keyAt r) (h.keyAt w))
    (b : Bool) (side : b = true ↔ descends h r) :
    ∃ c : Row n m → Bit, ∀ z : h.Badge,
      strand P.physical.A b (h.realToken r) z =
        P.trial b r z +
          ∑ w ∈ us.toFinset, c w * P.trial b w z := by
  have member (w : Row n m) : w ∈ P.peers r ↔ w ∈ us ∨ w = r ∨ w ∈ vs := by
    rw [active,List.mem_toFinset,List.mem_append,List.mem_cons]
  let unit := fun (w : Row n m) => P.trial b w
  have short (z : h.Badge) :
      strand P.physical.A b (h.realToken r) z =
        P.score r r * unit r z + ∑ w ∈ us.toFinset, P.score r w * unit w z := by
    rw [P.series_score permission live high b side]
    have sub : insert r us.toFinset ⊆ P.peers r := by
      intro w hw
      rw [member]
      simp only [mem_insert,List.mem_toFinset] at hw
      tauto
    rw [← Finset.sum_subset sub,Finset.sum_insert fresh]
    intro w hw nw
    have late : w ∈ vs := by
      rw [member] at hw
      simp only [mem_insert,List.mem_toFinset] at nw
      tauto
    rw [P.score_late live high (later w late),zero_mul]
  by_cases diag : P.score r r = 1
  · refine ⟨P.score r, fun z => ?_⟩
    rw [short,diag,one_mul]
  obtain ⟨x,key,sealed⟩ := P.score_diag live high diag
  obtain ⟨mem,none⟩ := P.chief_active permission live high
  have before : h.chief r ∈ us.toFinset := by
    rw [List.mem_toFinset]
    rcases (member _).mp mem with ok|eq|late
    · exact ok
    · rw [eq,key] at none
      contradiction
    have lt := later _ late
    rw [key,none] at lt
    exact False.elim lt
  refine ⟨fun w => P.score r w - if w = h.chief r then 1 else 0, fun z => ?_⟩
  have val : P.score r r = 0 := by
    by_contra nz
    exact diag (Pf.nonzero _ nz)
  rw [short,val,zero_mul,zero_add]
  simp only [sub_mul,ite_mul,one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',before, ite_true]
  rw [P.row_equivalent permission live high key sealed b z,add_sub_cancel]
end Scene

end GMP.Panels.FrozenChart
