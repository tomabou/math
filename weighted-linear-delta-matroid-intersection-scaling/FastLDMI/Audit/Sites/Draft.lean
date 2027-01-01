import FastLDMI.Audit.Sites.Gale
import FastLDMI.Audit.Sites.Split
import FastLDMI.Audit.Sites.Peel
import FastLDMI.Dune.Draft

/-!
Transport of sparse lists through the mixed large-star draft. Gale
prints the sites and a residue. The local pour runs on that residue,
the seed splitter gets its remainder, and `without` computes the two
representations of the final set in its original charged loop.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Coast

omit [Field K] in
theorem without_rows (d : Axis V) (s H : Finset V) :
    (without d s H).val.2 = order d (without d s H).val.1 := by
  obtain ⟨x,y,_⟩ := without_eq d s H
  exact y.trans (congrArg (order d) x.symm)

omit [Field K] in
theorem draft_time (t : ℕ) (X : Label V K) (L P N : List (Label V K)) :
    t+TF.emitCost (project L++[X.site])+TF.emitCost (project L)+
      TF.emitCost (project L)+TF.emitCost (project P) =
      t+(peel (L++[X])).time+(concat L P N).time := by
  rw [peel_time,concat_exact]
  simp only [project,TF.emitCost_eq,List.length_append,List.length_map,
    List.length_cons,List.length_nil]
  omega

variable [Fintype V] [DecidableEq K] {l r xs : List V} {q : V → V}
    {A : Site V K} {p : V} {H : Finset V} {Y : List (Site V K)}
    {J : List (Label V K)}

def draftFee := steps [.read,.read,.jump,.read,.read,.read,.read,.write,.write,.jump,
  .read,.read,.read,.read,.read,.jump,.read,.read,.read,.jump,.read,
  .jump,.read,.jump,.read,.jump,.read,.jump,.read,.write,.write]

inductive DraftRows (d : Axis V) (k : ℕ) (l r : List V) (h q : V → V)
    (B : Matrix V V K) (A : Site V K) (p : V) (H : Finset V) :
    List (Label V K) → List V → ℕ → Prop
  | run {R L X P N s t i j u} :
      GaleRows d (p::l) r h B A.zone (pivot d p K).val R t i →
      (peel R).result = some (L,X) →
      PourRows q B t (B p) P s j →
      SplitRows q B k s ∅ N u →
      DraftRows d k l r h q B A p H (concat L P N).result (without d X.site.zone H).val.2
        ((pivot d p K).time+i+j+u+(without d X.site.zone H).time+
          (peel R).time+(concat L P N).time+draftFee)

theorem draft_pad (z : Dune.Draft d k l r h q B A p H Y s m) :
    ∃ J, DraftRows d k l r h q B A p H J (order d s) m ∧ project J = Y ∧ Named d J := by
  cases z with
  | run a b c =>
    obtain ⟨R,y,e,n⟩ := gale_pad a
    obtain ⟨L,Z,w,rfl,h⟩ := List.map_eq_append_iff.mp e
    obtain ⟨X,rfl,rfl⟩ := List.map_eq_singleton_iff.mp h
    subst R
    obtain ⟨P,v,rfl⟩ := pour_pad b
    obtain ⟨N,t,rfl,f⟩ := split_pad rfl c
    have g := (pour_drop v).2.1
    have q := (Named.append.mp n).1
    rw [← without_rows,draft_time _ X L P N]
    refine ⟨_,.run y (peel_iff.mpr rfl) v t,?_,?_⟩
    · simp [concat_exact,project]
    rw [concat_exact]
    exact Named.append.mpr ⟨Named.append.mpr ⟨q,g⟩,f⟩

theorem draft_drop (z : DraftRows d k l r h q B A p H J xs m) :
    Dune.Draft d k l r h q B A p H (project J) xs.toFinset m ∧ Named d J ∧ Ready d xs := by
  cases z with
  | @run R L X P N s t i j u y e v b =>
    obtain rfl := peel_iff.mp e
    obtain ⟨a,n,r⟩ := gale_drop y
    obtain ⟨g,j,f⟩ := v.exact r
    obtain ⟨x,w⟩ := b.exact f
    have p := (Named.append.mp n).1
    obtain ⟨_,h,_⟩ := without_eq d X.site.zone H
    rw [← draft_time _ X L P N,concat_exact]
    refine ⟨?_,Named.append.mpr ⟨Named.append.mpr ⟨p,j⟩,w⟩,h.symm ▸ ready _ _⟩
    simp only [project,List.map_append,List.map_cons,List.map_nil] at a ⊢
    rw [without_rows,order_set]
    exact .run a g x

end FastLDMI.Audit.Sites
