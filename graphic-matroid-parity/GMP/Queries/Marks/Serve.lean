import GMP.Queries.Marks.Couple

/-!
# Exact queries on a coupled index

A receiving data structure supplies a row of nonzero true value, or
reports that no such row is marked. If it does not have a hit, a
walk search suffices. This lemma is independent of how the receiving
structure uses the current query.
-/

namespace GMP.Queries.Marks

open GMP.Cost GMP.Structures GMP.Structures.Mutations Net
open Keys (Bit Label)
open Keys.Index (Row Legal)
open Digit.Dynamic (original expand)

variable {A Y S Z E B : Type} {M F N h d c : ℕ} {rate : ℕ → ℕ}
  {s : Network d A} {v : Multiset (Head A)}
  {t : Keys.Test (Label d A) Y} {R : S → Multiset (Row A) → Prop}
  {w : S} {q : Reader Z A} {z : Z}

theorem coupled_empty {u : S} (k : R u 0)
    (a : Keys.Index.Works (viewTest t) rate) (b : A) (M F N h : ℕ) :
    Coupled M F N h d t 0 R ((init d t b (((M,F,1),N),h)).1,u) 0 := by
  refine ⟨load_init _ _,Net.empty d,empty_bounded _ _,?_,by rw [tagged_empty]; exact k⟩
  exact (init_spec a b M F N h 0).1

theorem Coupled.locate (g : Coupled M F N h d t 0 R (s,w) v)
    (a : Keys.Index.Works (viewTest t) rate) (pos : 0 < F)
    (l : Digit.Dynamic.Legal M F 0 N original v) (cover : N ≤ F^d)
    {p : ℕ → A → Y → Bit} (ok : reports d t p) :
    ∃ P : Multiset (Row A), Legal (capacity M d) P ∧ R w P ∧
      P.card + N*F ≤ N*F*2^d ∧
      (∀ x ∈ P.map Prod.snd, x ∈ expand original v) ∧
      ∀ (b : A) (y : Y) (r : A → Bit) (pot : ℕ → Bit),
        Raw v r (fun x => p h x y) pot → Tests q z r (expand original v) c →
        let j := Net.locate d t b q ((s,z),y)
        j.1.1 = (s,z) ∧ Reduces (expand original v) (P.map Prod.snd) r j.1.2 ∧
        j.2 ≤ rate h+3+2^d*(c+2) := by
  obtain ⟨empty,u,b,k,x⟩ := g
  obtain ⟨v,carry,n,sub,ans⟩ := k.locate (q := q) (z := z) (c := c) a pos l cover ok
  have e := settled carry empty
  subst v
  refine ⟨tagged d u,b.legal,x,?_,?_,?_⟩
  · rw [count]; exact n
  · rw [projection]; exact sub
  · rw [projection]; exact ans

def serve (g : Machine B Z A Y) (u : Machine S Z A E) :
    Machine (B × S) Z A (Y × E) :=
  fun i =>
  Cost.bind (frame g ((i.1.1.2,i.2.2),(i.1.1.1,i.1.2),i.2.1)) fun a =>
  branch (ret a.2.2.1)
    (fun _ => ret (((a.2.1.1,a.1.1),a.2.1.2),a.2.2))
    (fun _ =>
      let r := frame u (a.2.1.1,(a.1.1,a.2.1.2),a.1.2)
      ((((r.1.1,r.1.2.1.1),r.1.2.1.2),r.1.2.2),r.2))

theorem serve_checked {g : Machine B Z A Y} {u : Machine S Z A E}
    (a : Scalar Bit A) (b : Checked Bit g) (e : Checked Bit u) :
    Checked Bit (serve g u) := by certify_cost

theorem serve_spec {g : Machine B Z A Y} {u : Machine S Z A E}
    {x : B} {y : Y} {e : E} {U P : Multiset A} {r : A → Bit} {k : ℕ}
    (a : (g ((x,z),y)).1.1 = (x,z))
    (b : Reduces U P r (g ((x,z),y)).1.2) (cg : (g ((x,z),y)).2 ≤ c)
    (j : (u ((w,z),e)).1.1 = (w,z))
    (l : Located (fun i => i ∈ P ∧ r i ≠ 0) (u ((w,z),e)).1.2)
    (cu : (u ((w,z),e)).2 ≤ k) (sub : ∀ x ∈ P, x ∈ U) :
    let v := serve g u (((x,w),z),y,e)
    v.1.1 = ((x,w),z) ∧ Located (fun i => i ∈ U ∧ r i ≠ 0) v.1.2 ∧ v.2 ≤ c+k+2 := by
  have ans := b.finish _ l sub
  simp only [serve,Cost.bind,branch,ret,frame,a,j,Nat.zero_add]
  by_cases h : (g ((x,z),y)).1.2.1 = true
  · simp only [h,ite_true] at ans ⊢
    exact ⟨True.intro,ans,by omega⟩
  · simp only [h,Bool.false_eq_true,ite_false] at ans ⊢
    exact ⟨True.intro,ans,by omega⟩

end GMP.Queries.Marks
