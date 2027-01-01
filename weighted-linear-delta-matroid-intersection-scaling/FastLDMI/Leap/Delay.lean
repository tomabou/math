import FastLDMI.Leap.Whole

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Leap
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

theorem flat (z : Arbor.Change P x L d u) (r : d.mode i ≠ .full) (j : V) :
    joint (stage P.mate x d u) i j ≤ joint x i j := by
  change (if rename x d i = rename x d j then depth i j
    (replace P.mate x d u (rename x d i)) else 0) ≤ _
  split
  case isFalse => exact joint_nonneg ..
  rename_i e
  rw [replace,z.same (z.rename_group i),show rename x d i = x.m i from if_neg r,
    joint,if_pos (z.single r (z.rename_iff.mp e))]
  cases v : d.mode i with
  | off => exact le_rfl
  | pin => exact Meter.shorter_le i j _ z.time.positive.le
  | full => contradiction

theorem delay [DecidableEq K] (z : Scene P C x L) (t : Beam C x.q p f) (v : Axis V)
    (u : Whole C x) (r : h ∈ C) (b : ¬Ready C x p f h) :
    Meter.Shift C x (Grove.Code.run v C h P.mate x p f).val.store 0 := by
  let d := (Hunt.execute v C x.m (Pulse.cell x.B) x.q p f h).val
  have a : Hunt.Action x.m x.B x.q p f C d := (z.ready t).action (solved z t v h)
  intro i s j _
  have g : d.mode i ≠ .full := fun e => b (touch z t u r s (solved z t v h) e)
  rw [Grove.Code.run,Pulse.bind_val,Grove.Code.proceed_val z a t]
  change joint (Grove.clean C P.mate x d 1) i j ≤ _
  rw [Grove.clean,joint_trim,Grove.next, Meter.release_joint (Grove.Unit.interim z a),
    Meter.joint_layer C P.mate (subproblem C P).mate,add_zero]
  exact flat (z.change a) g j

variable {D : Store V K} {g : V → K} {X : Matrix V V K} {k : ℤ}

theorem length_limit (v : Span (inside C) e) (m : Raise P Q (inside C))
    (u : Forest P (inside C) D M)
    (b : Branch P (inside C) h q L l g D.toBed M)
    (z : Climbing e (inside C) P Q D x M X h g k) (p : 0 < k)
    (s : ∀ i ∈ C, D.m i ≠ D.m h → joint x i h ≤ increase P Q e + 1) :
    k ≤ 2*increase P Q e + 1 := by
  obtain ⟨i,y,d,r⟩ := Climbing.stronger m v b u z p
  have := s i y d
  omega


end
end FastLDMI.Leap
