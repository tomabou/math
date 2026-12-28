import GMP.Panels.Delta.Support
import GMP.Panels.Schedule.Ranks

namespace GMP.Panels.Delta

open GMP.Cost GMP.Search GMP.Graphic GMP.Search.Ordered.Input GMP.Search.Names
open GMP.Panels.FrozenChart GMP.Panels.Commit Finset
open scoped Classical symmDiff

variable {n m k i j c : ℕ} {G : Instance (Fin n) (Fin m)}
  {s : UMP.Selection m} {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}
  {h : FrozenChart G s t k a} {B C A : h.Bag} {ε : Bool} {J : h.Peak}
  {Z : Positions (Row n m)} {L U : Ledger} {r w : Row n m} {p : h.Loose}
  {g : h.Group} {xs : List (Row n m)} {u : Fin m}

attribute [local irreducible] charts pack


open Decoder

variable {Q R : UMP.Selection m} {x y : Array ℕ}

theorem size_recorded (ok : Recorded Q x) : x.size = Q.card := by
  have e : x.toList.toFinset = Q.map Fin.valEmbedding := by
    ext i
    rw [List.mem_toFinset,ok.2,mem_map]
    rfl
  rw [←card_map (f := Fin.valEmbedding),←e,List.toFinset_card_of_nodup ok.1,Array.length_toList]

theorem nil_recorded : Recorded (∅ : UMP.Selection m) #[] := by simp [Recorded]

theorem one_recorded (u : Fin m) : Recorded ({u} : UMP.Selection m) #[u.val] := by
  simp [Recorded,eq_comm]

theorem union_recorded (l : Recorded Q x) (r : Recorded R y) (apart : Disjoint Q R) :
    Recorded (Q ∪ R) (x ++ y) := by
  rw [Recorded,Array.toList_append]
  constructor
  · refine List.nodup_append.mpr ⟨l.1,r.1,?_⟩
    rintro i hi j hj rfl
    obtain ⟨u,hq,rfl⟩ := (l.2 _).mp hi
    obtain ⟨v,hr,eq⟩ := (r.2 _).mp hj
    exact Finset.disjoint_left.mp apart hq ((Fin.ext eq : v = u) ▸ hr)
  intro j
  simp only [List.mem_append,l.2,r.2,mem_union,or_and_right,exists_or]

end GMP.Panels.Delta

