import FastLDMI.Window.Guard

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan
noncomputable section
variable {V K F : Type} [Fintype V] [DecidableEq V] [Field K] [Field F]
  {D : Data V K} {M : Model D} {s : State V K} {P : Finset V}
  {i j : V} {φ : K →+* F} {u v : V → F}

namespace Settled
variable (a : Settled M s P)
include a

theorem kills_cut (z : s.Silent φ u)
    (out : a.frame.Out (lift φ (spare P (s.label D))) v)
    (i : V) : u ⬝ᵥ a.frame.cut i v = 0 := by
  cases g : a.frame.mode i with
  | off =>
    have y : a.frame.cut i v = 0 := by
      rw [← a.frame.cut_zero i]
      exact a.frame.cut_eq.mpr fun _ e => out.off _ ((a.frame.same e).trans g)
    rw [y,dotProduct_zero]
  | pin =>
    refine sum_eq_zero fun j _ => ?_
    by_cases e : a.frame.tag j = a.frame.tag i
    · have h := (a.frame.same e).trans g
      rw [show a.frame.cut i v j = v j from if_pos e]
      by_cases f : limited P D.hub j = j
      · by_cases p : j ∈ P
        · rw [limited,if_pos p] at f
          have q := a.pin z p ((a.mode p).symm.trans h)
          rw [f] at q
          rw [q,zero_mul]
        rw [a.alone p] at h; contradiction
      · rw [out.pin _ h f,mul_zero]
    · rw [show a.frame.cut i v j = 0 from if_neg e,mul_zero]
  | full =>
    rw [← Frame.cut_dot,a.proportional z g,smul_dotProduct,Frame.cut_dot,
      out.full i g,smul_zero]

theorem mark (i : V) : a.frame.tag (a.frame.tag i) = a.frame.tag i := by
  by_cases p : i ∈ P
  · simp [frame,limited,p,a.keep _ p,a.valid.shape.fix]
  simp [frame,limited,p]

theorem sum (v : V → F) :
    ∑ i ∈ univ.image a.frame.tag, a.frame.cut i v = v := by
  ext j
  rw [Finset.sum_apply,sum_eq_single (a.frame.tag j)]
  · exact if_pos (a.mark j).symm
  · intro i hi ne
    obtain ⟨k,_,rfl⟩ := mem_image.mp hi
    exact if_neg fun g => ne (g.trans (a.mark k)).symm
  · intro bad; exact (bad (mem_image_of_mem _ (mem_univ _))).elim

theorem kills (z : s.Silent φ u) (out : a.frame.Out (lift φ (spare P (s.label D))) v) :
    u ⬝ᵥ v = 0 := by
  rw [← a.sum v,dotProduct_sum]
  exact sum_eq_zero fun i _ => a.kills_cut z out i

theorem source (φ : K →+* F) :
    a.frame.In (lift φ (spare P (s.label D))) (lift φ D.c) := by
  apply a.incoming
  · intro i n
    rw [lift_dot]
    have e : D.c ⬝ᵥ s.vector i = 0 := a.valid.orth n (a := none) (State.known_none s) trivial
    rw [e,map_zero]
  · intro i p off
    have e : D.c i = 0 := a.off p off (State.known_none s)
    rw [lift,e,map_zero]

end Settled

end
end FastLDMI.Gliding
