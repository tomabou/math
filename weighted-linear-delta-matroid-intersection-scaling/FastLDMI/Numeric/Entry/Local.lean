import FastLDMI.Numeric.Carry

/-!
# Local price certificates at a numerical entry

Extend a tree by placing two copies of each pair at its indicated location.
All new and old terminals use the same rows of the split table. A local
price bound on every nonzero matrix entry gives the numerical lower bound
by the matching lemma, including for partial consumption of terminals.
-/

open Finset LDMI Sum

namespace FastLDMI.Numeric

open Scaling

variable {T I V K : Type}

namespace Tree

def place (B : Tree T V) (a : I → V) : Axes T I → V
  | inl x => B.pos x
  | inr (inl i) | inr (inr i) => a i

def append (B : Tree T V) (a : I → V) : Tree (Axes T I) V :=
  ⟨B.verts,B.edges,B.src,B.dst,B.shade,B.side,B.place a,B.len⟩

variable {B : Tree T V} {a : I → V}

theorem Shape.append (h : B.Shape) (w : ∀ i, a i ∈ B.verts) : (B.append a).Shape := by
  refine ⟨h.size,h.src_mem,h.dst_mem,?_,h.colored,h.cuts,h.route⟩
  rintro (x|(i|i))
  · exact h.placed x
  · exact w i
  · exact w i

variable [Fintype T] [Fintype I]

theorem unsplit (B : Tree T V) (a : I → V) : Unsplit (B.append a).cuts := by
  intro e he i
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp he
  rw [side_mem,side_mem]
  rfl

theorem restrict (B : Tree T V) (a : I → V) :
    restrictCuts (B.append a).cuts = B.cuts := by
  unfold restrictCuts cuts
  rw [List.map_map]
  apply List.map_congr_left
  intro e _
  simp only [Function.comp_apply,append,Prod.mk.injEq,and_true]
  ext i
  simp only [mem_toLeft,side_mem]
  rfl

theorem OddCuts.append (h : B.OddCuts univ) (a : I → V) :
    (B.append a).OddCuts univ := by
  intro e he pos
  let v := univ.filter fun i => B.side e (B.pos i)
  let d := univ.filter fun i => B.side e (a i)
  have eq : (B.append a).sideSet e = axes v d := by
    ext x
    rcases x with x|(i|i) <;> simp [v,d,side_mem] <;> rfl
  change ((B.append a).sideSet e).card % 2 = _
  rw [eq,axes_card]
  have p : v.card % 2 = 1 := h e he pos
  omega

end Tree

namespace Entry

variable {B : Tree T V} {a : I → V} {A : Mat (Axes T I) K}
    {p : Axes T I → ℤ} {l : ℤ} {w : I → ℤ}

/-- Local bounds before division into logical pairs. The scale of p is
the same as that of the numerical digit. -/
def Fits [Field K] (B : Tree T V) (a : I → V) (A : Mat (Axes T I) K)
    (p : Axes T I → ℤ) : Prop :=
  ∀ x y, Edge A x y → (B.metric (B.place a x) (B.place a y) : ℤ) ≤ p x + p y

variable [DecidableEq T] [DecidableEq I] [Fintype T] [Fintype I] [Field K]

theorem Fits.lower (h : Fits B a A p) (alt : Alt A) :
    (Chart.mk A univ (pairSum p) (terminalSum p)).lower B.cuts := by
  have q := chart_entry p alt (B.unsplit a) (by
    intro x y e
    rw [Tree.cuts_distance]
    exact h _ _ e)
  rw [Tree.restrict] at q
  exact q

def beginFace (A : Mat (Axes T I) K) (c : I → ℤ) (p₀ : T → ℤ) (l : ℤ) :
    Face T I K :=
  ⟨⟨A,univ,c,p₀⟩,∅,fun _ => Mark.restart l⟩

theorem Fits.valid (h : Fits B a A p) (alt : Alt A) (sh : B.Shape)
    (odd : B.OddCuts univ) (parity : B.Aligned univ (terminalSum p))
    (cost : pairSum p = marked w (fun _ => l)) (feas : ∃ s, Complete A s) :
    Valid A w B (beginFace A (pairSum p) (terminalSum p) l) := by
  refine ⟨Chart.origin_start alt _ _,?_,h.lower alt,sh,odd,parity,feas⟩
  rw [cost]
  exact Chart.signed_start _ _ _

omit [DecidableEq T] [DecidableEq I] [Fintype I] [Field K] in
theorem initialPotential (B : Tree T V) (A : Mat (Axes T I) K)
    (c w : I → ℤ) (p₀ : T → ℤ) (l : ℤ) :
    ((beginFace A c p₀ l).snap B).potential w = total p₀ univ + B.lengthSum := by
  simp [beginFace,Face.snap,Snapshot.potential,Snapshot.paid,Snapshot.cost,total]

end Entry
end FastLDMI.Numeric
