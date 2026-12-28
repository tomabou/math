import GMP.Structures.Generate

/-!
# Applying an indexed transformation to all current rows

The specification uses multisets. The implementation traverses
the supplied enumeration in order. The notation for a multiset
map here does not denote a primitive operation.
-/

namespace GMP.Structures.Generation

open GMP.Cost GMP.Structures.Mutations

variable {A B E F S : Type} {n c u : ℕ} {e : E} {b : B}
  {r : Read E A} {f : WithState B A S} {g : A → S} {x : Multiset A}

def Mapped (f : WithState B A S) (b : B) (x : Multiset A) (g : A → S) (c : ℕ) :=
  ∀ a ∈ x, (f (b,a)).1 = (b,g a) ∧ (f (b,a)).2 ≤ c

def applyTo (r : Read E A) (f : WithState B A S) (blank : S) :=
  fill (via r f) blank

theorem applyTo_checked [Field F] [DecidableEq F] (a : Scalar F S) (blank : S)
    (h : Expr F r) (k : Checked F f) : Checked F (applyTo r f blank) :=
  fill_checked a (via_checked h k) blank

theorem Mapped.run (a : Mapped f b x g c) (l : collect r e n = x)
    (time : ∀ i < n, (r (e,i)).2 ≤ u) (blank : S) :
    let z := applyTo r f blank (n,e,b)
    z.1.1 = (e,b) ∧ collect (read blank) z.1.2 n = x.map g ∧
    z.2 ≤ 3+n*(u+c+8) := by
  subst x
  let out (i : ℕ) := g (r (e,i)).1
  have acts : Calls (via r f) (e,b) n out (u+c+1) := by
    intro i hi
    have t := time i hi
    obtain ⟨v,w⟩ := a _ (collect_mem.mpr ⟨i,hi,rfl⟩)
    simp only [via,Cost.bind,frame,v,out]
    exact ⟨True.intro,by omega⟩
  have p := acts.spec blank
  refine ⟨p.1,?_,p.2.2⟩
  exact (p.2.1.collect blank).trans (by simp only [collect,out,Multiset.map_coe,List.map_map]; rfl)

theorem collect_size (r : Read E A) (e : E) (n : ℕ) : (collect r e n).card = n := by
  simp [collect]

end GMP.Structures.Generation
