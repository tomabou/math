import GMP.Time.Search.AtlasTap

/-!
# The marked frontier separates local and union contacts
-/

namespace GMP.Search.Atlas

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

variable {s : GMP.Cluster.Store} {p : Tree} {K N H i j e : ℕ}

open Cliff

variable {a : Four} {f h : ℕ} {q : Parcel.Directory}

namespace Tiling

variable (l : Tiling s K H p)
include l

theorem ascend {i e : ℕ} (r : marked s p a 1)
    (x : p.node i) (m : ¬marked s p a i) (y : regionAt s p i e) :
    ∃ j, Border s p a j ∧ regionAt s p j e := by
  have n : i ≠ 1 := fun w => m (w ▸ r)
  have v := (l.proper.parent x n).1
  by_cases b : marked s p a (p.parent i)
  · exact ⟨i,⟨⟨v,((l.proper.family _ _ v x).mp rfl).1,b⟩,x,m⟩,y⟩
  exact ascend r v b (l.above v x rfl y)
termination_by i
decreasing_by exact l.proper.smaller _ x

theorem border_iff (g : GMP.Near.Physical s N K H) (w : Indexed s N p q)
    (u : contained N a) (r : Valid N f) :
    (∃ j, Border s p a j ∧ regionAt s p j f) ↔ ¬marked s p a (q f).2 := by
  have v := w.locate _ r
  constructor
  · rintro ⟨j,n,y⟩ m
    obtain ⟨t,d,e⟩ := l.owner_path v.1 n.node v.2 y
    exact n.clear (e ▸ l.up_mark v.1.1 d m)
  exact fun x => l.ascend ⟨0,by decide,l.whole g (u 0 (by decide))⟩ v.1.1 x v.2

end Tiling

variable {w : Ink} {b : Bit} {zs : List Zone}

theorem Report.reaches (ok : Report s p (marks s w) h (· < 4) zs)
    (l : Tiling s K H p) (g : GMP.Near.Physical s N K H)
    (idx : Indexed s N p q) (L : Layout s N K H) (G : Incidence s N)
    (valid : validInk N w) (r : Valid N f) :
    (∃ z ∈ zs, tap s p w f b z) ↔ ¬marked s p (marks s w) (q f).2 ∧ wash s w f = b := by
  have u : contained N (marks s w) :=
    fun _ _ => mark_valid G valid (item_listed _ _)
  rw [← l.border_iff g idx u r]
  constructor
  · rintro ⟨z,x,y⟩
    obtain ⟨⟨j,v,t,_⟩,e⟩ := (tap_iff l L G (ok.valid _ x) valid r.2).mp y
    exact ⟨⟨_,v,t⟩,e⟩
  rintro ⟨⟨j,v,t⟩,e⟩
  have loaded := (ok.exact _).mpr
    ⟨v.active,(leader_eq v.active.1 v.active.2.2).1⟩
  obtain ⟨z,x,y⟩ := List.mem_flatMap.mp loaded
  exact ⟨_,x,(tap_iff l L G (ok.valid _ x) valid r.2).mpr ⟨⟨_,v,t,y⟩,e⟩⟩

end GMP.Search.Atlas

