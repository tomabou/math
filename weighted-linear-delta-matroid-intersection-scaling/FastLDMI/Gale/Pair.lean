import FastLDMI.Gale.View

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Gale
open Arms Polar Port
noncomputable section

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
    {h q : V → V} {B : Matrix V V K} {s t u d z H : Finset V}
    {f g a b w x y : V → K} {i j k : V} {A X Y : Site V K}
    {L P R : List (Site V K)}

open Star
variable {p : V}

omit [Fintype V] in
theorem inPair (q : ∀ i, h (h i) = h i) (g : h i = p) (m : i ≠ p) :
    Shape h {p,i} := by
  have w : Distinct h {i} := distinct_iff.mpr ⟨by simpa using Set.injOn_singleton h i,
    fun j n => by rw [mem_singleton.mp n,g];simpa using m.symm⟩
  have v : spread h {i} = {p,i} := by ext; simp [spread_mem,g,eq_comm]
  rw [←v]
  exact shape q w

omit [Fintype V] in
theorem unit_supp (i : V) (v : i ∈ s) : Supp s (unitVec K i) := by
  intro j n
  exact delta _ _ |>.trans (if_neg (show i ≠ j from fun e => n (e ▸ v)))

theorem pairTwin (z : Broken B {p,i}) (e : p ≠ i) (r : B p i = 0) :
    Twin B {p,i} (unitVec K p) (unitVec K i) := by
  have l : Null B {p,i} (unitVec K p) := by
    refine ⟨unit_supp _ (by simp),?_⟩
    intro j n;change B j ⬝ᵥ unitVec K p = _
    rw [dot_unit]
    rcases mem_insert.mp n with rfl|n
    · exact z.alt.diag _
    rw [mem_singleton.mp n,z.alt.skew,r,neg_zero]
  have m : Null B {p,i} (unitVec K i) := by
    refine ⟨unit_supp _ (by simp),?_⟩
    intro j n;change B j ⬝ᵥ unitVec K i = _
    rw [dot_unit]
    rcases mem_insert.mp n with rfl|n
    · exact r
    rw [mem_singleton.mp n,z.alt.diag]
  refine ⟨l.1,m.1,?_⟩
  intro f g
  rw [z.test]
  constructor
  · refine fun a => wedge_ne l m ?_ a (fun k => ?_)
    · intro c d w
      exact ⟨by simpa [e] using congrFun w i,by simpa [Ne.symm e] using congrFun w p⟩
    simpa using congrFun k p
  intro n v h x y
  have w : v = v p • unitVec K p + v i • unitVec K i := by
    ext j
    by_cases q : j = p
    · subst j; simp [Ne.symm e]
    by_cases k : j = i
    · subst j;simp [e]
    simp [h.1 j (by simp [k,q]),Ne.symm k,Ne.symm q]
  have a := wedge_injective _ _ n (by rwa [←w]) (by rwa [←w])
  rw [w,a.1,a.2,zero_smul,zero_smul,zero_add]


end
end FastLDMI.Gale
