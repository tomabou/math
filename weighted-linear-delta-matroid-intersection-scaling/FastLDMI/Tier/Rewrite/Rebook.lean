import FastLDMI.Tier.Rewrite.Match

/-! # Sharing the offset array across disjoint children -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Rewrite
open Polar Arbor Sectional
noncomputable section
variable {V U I K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq U] [Fintype U] [DecidableEq I] [Fintype I]
  {C E : V → Prop} {a : U → V} {f : V → K} {l t : ℤ}
  {h i j b : V} {h₀ h₁ h₂ : U} {u : Store V K} {x : Bed V K}
  {P Q P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {o o' p q w : V → ℤ} {L B J : Matrix V V K} {c : V → Twig V K} {y : Twig V K}
  {J₀ : Finset U} {D : Finset V}

variable {S : Selection V K}

namespace Selection
variable {d : Disk V K}
omit [Fintype V]

theorem tile (s : Span C a) (u : ∀ i, C i → o i = o' i) :
    (S.updated o).tile a q M = (S.updated o').tile a q M := by
  simp only [Book.tile,updated,fun i => u _ (s.mem i)]

theorem atom (v : Atom (S.updated o) Y C M L B) (u : ∀ i, C i → o i = o' i) :
    Atom (S.updated o') Y C M L B :=
  ⟨v.openAt,fun i z => (u i z).symm.trans (v.zero i z),v.alt,v.coord⟩

theorem stem (v : Stem (S.updated o) C h q M l f p) (u : ∀ i, C i → o i = o' i) :
    Stem (S.updated o') C h q M l f p := by
  refine ⟨v.positive,v.center,v.ordinary,v.parity,v.ready,v.prices,?_,?_⟩
  · intro U _ _ a s
    rw [← tile s u]; exact v.base s
  intro U _ _ a s i y
  rw [← tile s u]; exact v.top s i y

theorem cluster (v : Cluster (S.updated o) C h q M) (u : ∀ i, C i → o i = o' i) :
    Cluster (S.updated o') C h q M := by
  refine ⟨v.center,v.mate,v.isolated,v.parity,?_,?_,?_⟩
  · intro p U _ _ a s q
    rw [← tile s u]; exact v.point p s q
  · intro U _ _ a s i y
    rw [← tile s u]; exact v.good s i y
  intro U _ _ a s i y
  rw [← tile s u]; exact v.covered s i y

theorem sheet (v : Sheet (S.updated o) C x M) (u : ∀ i, C i → o i = o' i) :
    Sheet (S.updated o') C x M :=
  ⟨v.fixed,fun i e => cluster (v.faces i e) (fun j z => u j z.1),
    v.block,v.price,v.skew,v.diag,v.border⟩

theorem branch (v : Tier.Branch (S.updated o) C h q M l f x A) (u : ∀ i, C i → o i = o' i) :
    Tier.Branch (S.updated o') C h q M l f x A :=
  ⟨stem v.toStem u,sheet v.low u,v.split,v.map⟩

theorem held (v : Holds (S.updated o) P₀ C h d A M f) (u : ∀ i, C i → o i = o' i) :
    Holds (S.updated o') P₀ C h d A M f := by
  refine ⟨v.start,v.mate,v.payment,v.hidden,v.sparse,v.valid,?_⟩
  intro U _ _ a s i j b c
  rw [← tile s u]; exact v.effect s i j b c

theorem stored (v : Stored (S.updated o) Y C h q M y) (u : ∀ i, C i → o i = o' i) :
    Stored (S.updated o') Y C h q M y := by
  generalize hv : S.updated o = R at v
  induction v with
  | point a b => cases hv; exact .point (atom a u) b
  | pair a b => cases hv; exact .pair (atom a u) b
  | fork b k ih => cases hv; exact .fork (branch b u) fun i z => ih i z (fun j c => u j c.1) rfl
  | held b k => cases hv; exact .held ⟨stem b.toStem u,b.old,held b.held u,b.room,b.owner,b.entry⟩ k

end Selection

end
end FastLDMI.Tier.Rewrite
