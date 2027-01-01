import FastLDMI.Audit.Sites.Stage
import FastLDMI.Audit.Sites.Setup
import FastLDMI.Audit.Sites.Terminal

/-!
Compile the parent with the lifted permission table and closures. Names
on the left of equality premises are references bound to previous results.
There is no equality test between arrays or circuit outputs.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section
variable [DecidableEq K] {N : List (Bundle V K)} {A : Label V K} {D : Finset V}
    {u : V → V} {o : Extended.Reply V K}

inductive WeaveRows (B : Matrix V V K) (A : Label V K) (D : Finset V) (u : V → V)
    (N : List (Bundle V K)) : Extended.Reply V K → ℕ → Prop
  | run {p n F a J b k r} :
      p = stage N →
      n = p.result.2 →
      F = setupRows n B A.site p.result.1 →
      a = openRows A.site.zone D u N n →
      Shield.Print (TF.standardOrder n) F.result.1 F.result.2 a.result J b k →
      r = finishRows A.rows D u A.site (TF.joined p.result.1 (TF.standardOrder n) F.result.1 J) b →
      WeaveRows B A D u N r.result (p.time+F.time+a.time+k+r.time)

theorem weave_iff (v : Ready d A.rows) (w : Ordered d N) :
    Loom.Weave d B A.site D u (blocks N) o m ↔ WeaveRows B A D u N o m := by
  have h : A.rows = order d A.site.zone := v
  constructor
  · intro z
    cases z with
    | @run n J a k e t =>
      exact .run (stage_exact N).symm e (setup_exact _ _ _ _).symm (open_exact _ _ _ _ w).symm t
        (finish_exact h D u _ _).symm
  intro z
  cases z with
  | @run p n F a J b k r y e i q g x =>
    rw [stage_exact] at y
    rw [setup_exact] at i
    rw [open_exact _ _ _ _ w] at q
    rw [finish_exact h] at x
    subst p F a r
    exact .run e g

end

end FastLDMI.Audit.Sites
