import FastLDMI.TS2.Strip.Valid

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.TS2
open Polar Arms
noncomputable section
namespace Strip

open Pulse (ref read put tab cons roll fmul fadd fsub fneg bind_val bind_time ref_val ref_time
  roll_val roll_le tab_val tab_le test test_val test_time)
open Star (unitVec)
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h : V → V} {B : Matrix V V K} {s t D E W : Finset V}
    {f g : V → K} {i j : V} {a b c d : K} {n k : ℕ}

theorem pair_zero (c : Clean h B {i,j}) : B i j = 0 := by
  by_contra e
  have z := c.none _ Subset.rfl c.whole ((reg_two c.alt).mpr e)
  simp at z

theorem unit_null (c : Clean h B {i,j}) : Null B {i,j} (unitVec K i) := by
  refine ⟨?_,?_⟩
  · intro w a
    have p : w ≠ i := by intro e;subst w;simp at a
    simp [unitVec,p]
  intro w a
  change B w ⬝ᵥ unitVec K i = 0
  rw [Star.dot_unit]
  rcases mem_insert.mp a with rfl|e
  · exact c.alt.diag _
  rw [mem_singleton.mp e,c.alt.skew,pair_zero c,neg_zero]

theorem unit_expand (e : i ≠ j) (a : Supp {i,j} f) :
    f = f i • unitVec K i + f j • unitVec K j := by
  ext w
  by_cases p : w = i
  · subst w;simp [unitVec,e]
  by_cases q : w = j
  · subst w;simp [unitVec,e.symm]
  simp [unitVec,p,q,a w (by simp [p,q])]

theorem pair_twin (e : i ≠ j) (c : Clean h B {i,j}) :
    Twin B {i,j} (unitVec K i) (unitVec K j) := by
  have p := unit_null c
  have m : Null B {i,j} (unitVec K j) := by rw [pair_comm];exact unit_null (by rwa [pair_comm])
  have z := c.broken Subset.rfl c.whole ⟨i,mem_insert_self ..⟩
  refine ⟨p.1,m.1,?_⟩
  intro f g
  rw [z.test]
  constructor
  · intro h
    refine wedge_ne p m ?_ h ?_
    · intro x y a
      exact ⟨by simpa [unitVec,e.symm] using congrFun a j,
        by simpa [unitVec,e] using congrFun a i⟩
    intro b
    simpa [unitVec] using congrFun b i
  intro a u b k l
  have t := unit_expand e b.1
  rw [t] at k l ⊢
  obtain ⟨p,q⟩ := wedge_injective _ _ a k l
  rw [p,q,zero_smul,zero_smul,add_zero]

def pair (K : Type) [Field K] (i j : V) : Rope V K := [(i,1,0),(j,0,1)]

theorem pair_valid (e : i ≠ j) (c : Clean h B {i,j}) : Valid B {i,j} (pair K i j) := by
  refine ⟨by rw [card_pair e];exact Nat.le_refl _,by simp [pair],fun _ => ?_⟩
  simpa [pair,one,two] using pair_twin e c

end Strip

end
end FastLDMI.TS2
