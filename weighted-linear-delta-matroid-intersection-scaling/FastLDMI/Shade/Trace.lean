import FastLDMI.Shade.Stay

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Shade
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}
open Small Isle
variable {τ : Twig V K} {t n B : ℕ} {d : Motion.Decision V K}
open Stability
open Motion
variable {F : V → Answer V K} {Z : V → Matrix V V K} {z : Answer V K}

variable [DecidableEq K]

theorem stay_jump (z : Scene P C x L) (v : Leap.High C x p f h)
    (s : 0 < u) (a : i ∈ C) (r : j ∈ C) (k : j ∈ D) :
    Stay D C i j x (Leap.soar C x h f u) u := by
  apply Stay.constant _ ((v.lift z s).shift i a j r)
  have g := (v.iff z i).mpr a
  have d := (v.iff z j).mpr r
  have b : ¬quiet D (part C x.m (x.m i)) := marked (mem_part.mpr ⟨r,d.trans g.symm⟩) k
  apply Eq.trans _ ((prune_edit D C i (Leap.raised C x h f u)).same b)
  simp only [travel,Leap.raised,Leap.lengthen,if_pos g]
  exact (prolong_edit ..).same b

theorem stay_trace {o : Leap.Report V K} (v : Leap.Trace P C h x L p f l o M)
    (a : i ∈ C) (r : j ∈ C) (k : j ∈ D) :
    Stay D C i j x o.store l := by
  induction v with
  | nil => exact Stay.constant rfl (by rw [add_zero];exact le_rfl)
  | endRun z _ b s => exact stay_jump z b s a r k
  | @tick x L p f u z o M y _ w _ t ih =>
    have e : Stay D C i j x z.store 1 := by
      rw [w.eqn]
      exact stay_layer y w.found _ r k
    exact e.trans ih


end
end FastLDMI.Shade
