import FastLDMI.Arms.Restore.Groups


open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.Restore
open Polar

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B C : Matrix V V K} {D s t u q : Finset V}
    {X Y : Site V K} {J : Set (V → K)} {P L : List (Site V K)}
    {f g r x y z a b w : V → K}

variable {I : Type} [DecidableEq I] {S F U : Finset V}
    {A : I → Site V K} {T M : Finset I} {i j : I} {l : V}

variable {P : Finset I} {N : Finset V} {R : I → Finset V}

variable {Z : I → Finset (Site V K)}
namespace Restart

variable (p : Restart h B C S D F U A T M P N R)
    (lost : Removed h B C D U A T M P N R Z)
include p


open scoped Classical
include lost

theorem on_live (m : i ∈ P) (n : j ∈ T \ P) (d : X ∈ Z j)
    (e : l ∈ (A i).zone) : X.off (C l) := by
  have h := p.old_live m
  have u := lost j n
  have y := h.space u.stage p.project
    (p.cut.orth _ (mem_sdiff.mp n).1 _ (mem_sdiff.mp (p.live m)).1
      (fun e => (mem_sdiff.mp n).2 (e.symm ▸ m)))
    (p.active m) (fun _ k => h.unused k) (u.inner X d)
  have t : ¬ (A i).feeds X C := fun a => a (u.input _ d _
    (mem_union_right _ (mem_image_of_mem _ m)))
  exact (u.active _ d).off_of (fun _ g => y.missed t g e)

theorem on_other (m : i ∈ T \ P) (n : j ∈ T \ P) (d : X ∈ Z j)
    (e : l ∈ residue R M i) : X.off (C l) := by
  by_cases k : j = i
  · subst j
    exact (lost i m).own _ d _ e
  apply ((lost j n).active _ d).off_of
  intro x y
  exact (lost i m).stage.link (lost j n).stage p.project
    (p.cut.orth _ (mem_sdiff.mp n).1 _ (mem_sdiff.mp m).1 k)
    ((lost i m).outer _ e) ((lost j n).inner X d _ y)

theorem cleared (m : l ∈ S \ D) (b : dark id ((T \ P).biUnion Z) l) :
    l ∈ keep A P ∪ M.biUnion R ∧ ∀ X ∈ (T \ P).biUnion Z, X.off (C l) := by
  obtain ⟨i,k,t⟩ := p.locate m
  by_cases n : i ∈ P
  · refine ⟨mem_union_left _ (mem_biUnion.mpr ⟨i,n,(mem_sdiff.mp t).1⟩),fun X d => ?_⟩
    obtain ⟨j,e,v⟩ := mem_biUnion.mp d
    exact p.on_live lost n e v (mem_sdiff.mp t).1
  have u := mem_sdiff.mpr ⟨k,n⟩
  have e := ((lost i u).rest l).mpr
    ⟨t,fun X y => b _ (mem_biUnion.mpr ⟨i,u,y⟩)⟩
  have good : i ∈ M := by
    by_contra z
    simp [residue,z] at e
  refine ⟨mem_union_right _ (mem_biUnion.mpr ⟨i,good,by simpa [residue,good] using e⟩),?_⟩
  intro X d
  obtain ⟨j,n,y⟩ := mem_biUnion.mp d
  exact p.on_other lost u n y e

theorem safe (m : q ⊆ S \ D) (w : Whole h q) (u : t ⊆ N) (e : Reg C (q ∪ t)) :
    q ⊆ keep A P ∪ M.biUnion R := by
  have net := p.network lost
  have k : ∀ j ∈ t, dark id ((T \ P).biUnion Z) j :=
    fun j n X y b => disjoint_left.mp p.terminals (u n) (net.sub _ y b)
  have h : ∀ j ∈ q ∪ t, dark id ((T \ P).biUnion Z) j →
      ∀ X ∈ (T \ P).biUnion Z, X.off (C j) := by
    intro j b d X y
    rcases mem_union.mp b with s|s
    · exact (p.cleared lost (m s) d).2 _ y
    obtain ⟨i,t,g⟩ := mem_biUnion.mp y
    exact (lost i t).input _ g _ (mem_union_left _ (u s))
  exact fun j v => (p.cleared lost (m v) (discard net w k h e _ v)).1


end Restart
end FastLDMI.Arms.Restore
