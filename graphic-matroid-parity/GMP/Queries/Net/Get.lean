import GMP.Queries.Net.Terminal
import GMP.Structures.Located

namespace GMP.Queries.Net

open GMP.Cost GMP.Structures GMP.Structures.Mutations
open Digit.Dynamic

variable {A Y R : Type} {T : Keys.Test A Y} {M N F j h : ℕ}
  {s : Terminal A} {v : Multiset (Row A)} {f : A → List R} {rate : ℕ → ℕ}

def selected (T : Keys.Test A Y) (h : ℕ) (s : Multiset (Row A)) (y : Y) (x : A) :=
  (∃ w ∈ s, w.2.2.2 = x) ∧ T.Hit h x y

theorem get_spec (w : Keys.Index.Works (viewTest T) rate)
    (g : indexed T M h s v) (l : Legal M F j N f v) (b : A) (y : Y) :
    let z := getWalk T b (s,y)
    z.1.1 = s ∧ Located (selected T h v y) z.1.2 ∧ z.2 ≤ rate h+3 := by
  let t := Keys.Index.query (viewTest T) (s.2,y)
  have p := w.answer g.2 (smaller l) y
  refine ⟨Prod.ext rfl p.1,⟨?_,?_⟩,?_⟩
  · intro e
    obtain ⟨⟨i,j,x⟩,a,ht⟩ := p.2.1.1 e
    let u : Row A := (t.1.2.2,i,j,x)
    have m : u ∈ v := a
    have read := (g.1.2 _ (l.good _ m).1 u).mpr ⟨m,rfl⟩
    change s.1[t.1.2.2]? = some (true,t.1.2.2,i,j,x) at read
    change selected T h v y (s.1[t.1.2.2]?.getD (false,0,0,0,b)).2.2.2.2
    rw [read]
    exact ⟨⟨_,m,rfl⟩,ht⟩
  · rintro x ⟨⟨⟨i,a⟩,r,rfl⟩,ht⟩
    exact p.2.1.2 ⟨i,a,r,ht⟩
  · change t.2+(1+0+1)+1 ≤ _
    have c : t.2 ≤ rate h := p.2.2
    omega

end GMP.Queries.Net
