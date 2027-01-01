import FastLDMI.Blocking.Route.Window

/-! Exact physical recovery and maximality at the chosen two sources.
Increasing the support in a single band strictly raises its priority,
including when a previously empty band starts being used. -/

namespace FastLDMI.Blocking.Route
open LDMI Finset Matrix Arms Arms.Dag Arms.TF Polar
open scoped symmDiff Matrix
noncomputable section

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B C : Matrix V V K} {f g x y z : V → K}
  {s t u q D F U N : Finset V} {p r a b j l : V}
  {E E' : List (Arms.Slot V K)}
variable {I : Type} [Fintype I] [LinearOrder I]
  {A : I → I → K} {S L P Q R W : Finset I}
  {v : I → V → K} {d : I → Finset V} {tgt left right : I → K}
  {i k m n c e : I} {X Y : Band I V K} {G H J : List (Band I V K)}
variable {src : I → V}


def mark (d : I → Finset V) (S P : Finset I) (p r : V) :=
  TF.gather d (P \ S) ∪ {p,r}

namespace Window
variable (z₀ : Window h B s p r G v d src A S L left right)
include z₀

omit [Fintype I] in
theorem supported (a : Available Q G) : Q ⊆ L \ S := by
  intro j b
  obtain ⟨X,y,k⟩ := a j b
  exact z₀.members _ y k

theorem works (ai : i ∈ S) (ak : k ∈ S) (ne : i ≠ k) (z : Virtual B v G Q E)
    (e : Passes B p r (src i) (src k) E) :
    ({i,k} ∪ Q) ⊆ L ∧ Works A S ({i,k} ∪ Q) left right := by
  have o := z₀.supported z.available
  have c : ({i,k} : Finset I) ⊆ S := insert_subset ai (singleton_subset_iff.mpr ak)
  have h : Disjoint Q S := disjoint_left.mpr fun _ b => (mem_sdiff.mp (o b)).2
  have l := union_subset (c.trans z₀.start) (o.trans sdiff_subset)
  have u : ({i,k} ∪ Q) ∩ S = ({i,k} : Finset I) := by
    rw [union_inter_distrib_right,disjoint_iff_inter_eq_empty.mp h,union_empty,inter_eq_left.mpr c]
  have y : ({i,k} ∪ Q) \ S = Q := by
    rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr c,empty_union,sdiff_eq_self_of_disjoint h]
  exact ⟨l,(z₀.compare_iff l u ne).mpr ⟨_,y.symm ▸ z,e⟩⟩

theorem dominates (opt : Best A S L P left right)
    (a : P ∩ S = {i,k}) (ne : i ≠ k) (z : Virtual B v G Q E)
    (e : Passes B p r (src i) (src k) E) : Beats (P \ S) Q := by
  have ai : i ∈ P ∩ S := by simp [a]
  have ak : k ∈ P ∩ S := by simp [a]
  obtain ⟨r,y⟩ := z₀.works (mem_inter.mp ai).2 (mem_inter.mp ak).2 ne z e
  intro j n m
  have b := (mem_sdiff.mp (z₀.supported z.available n)).2
  obtain ⟨l,p,h,u⟩ := opt.2.2 _ r y j (mem_union_right _ n)
    (fun t => m (mem_sdiff.mpr ⟨t,b⟩))
  exact ⟨l,mem_sdiff.mpr ⟨p,fun t => h (mem_union_left _ (a ▸ mem_inter.mpr ⟨p,t⟩))⟩,
    fun t => h (mem_union_right _ t),u⟩

theorem feasible (opt : Best A S L P left right)
    (a : P ∩ S = {i,k}) (ne : i ≠ k) :
    Feasible h B s p r (src i) (src k) (mark d S P p r) := by
  have ai := (mem_inter.mp (show i ∈ P ∩ S by simp [a])).2
  have ak := (mem_inter.mp (show k ∈ P ∩ S by simp [a])).2
  obtain ⟨_,q,z⟩ := (z₀.compare_iff opt.1 a ne).mp opt.2.1
  obtain ⟨Q,_,t,m,n,E,f⟩ := q.rise z₀.ready z₀.align z
  have u := z₀.real (z₀.outside _ ai) (z₀.outside _ ak) (z₀.distinct ai ak ne) t m
  obtain ⟨R,_,v,w,j,_⟩ := f.expand z₀.ready z₀.align z₀.chain t Subset.rfl m
  have y := (TF.cycle (z₀.dominates opt a ne v w) j n).2
  have k := TF.against n (y ▸ (z₀.dominates opt a ne v w))
  rw [k] at u
  exact u

theorem peak (opt : Best A S L P left right)
    (a : P ∩ S = {i,k}) (ne : i ≠ k) :
    Peak h B s p r (src i) (src k) (mark d S P p r) := by
  refine ⟨z₀.feasible opt a ne,?_⟩
  intro u l g
  have ai := (mem_inter.mp (show i ∈ P ∩ S by simp [a])).2
  have ak := (mem_inter.mp (show k ∈ P ∩ S by simp [a])).2
  obtain ⟨_,t,z⟩ := z₀.extract (z₀.outside _ ai) (z₀.outside _ ak)
    (z₀.distinct ai ak ne) g
  obtain ⟨_,q,_⟩ := (z₀.compare_iff opt.1 a ne).mp opt.2.1
  have y : TF.gather d (P \ S) ⊆ u \ {p,r} := fun _ m => mem_sdiff.mpr
    ⟨l (mem_union_left _ m),(mem_sdiff.mp ((q.available.decoded z₀.ready z₀.chain) m)).2⟩
  obtain ⟨R,_,v,w,j,f⟩ := q.expand z₀.ready z₀.align z₀.chain t y z
  have e := TF.against (z₀.dominates opt a ne v w) j
  rw [mark,f e,sdiff_union_of_subset g.2.2.1]

theorem offered (ai : i ∈ S) (ak : k ∈ S) (ne : i ≠ k)
    (g : Feasible h B s p r (src i) (src k) t) :
    ∃ P ⊆ L, Works A S P left right := by
  obtain ⟨_,t,z⟩ := z₀.extract (z₀.outside _ ai) (z₀.outside _ ak)
    (z₀.distinct ai ak ne) g
  obtain ⟨R,_,v,w,_⟩ := (Virtual.empty (B:=B) (v:=v) G).expand
    z₀.ready z₀.align z₀.chain t (by simp [TF.gather]) z
  exact ⟨_,z₀.works ai ak ne v w⟩

end Window
end
end FastLDMI.Blocking.Route
