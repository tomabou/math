import FastLDMI.Meter.Depth

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Meter
open Arbor Polar Motion Isle Stability
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}

open scoped Classical

theorem shorter_le (i j : V) (t : Twig V K) (pos : 0 ≤ u) :
    depth i j (shorter u t) ≤ depth i j t := by
  cases t with
  | point | pair => exact le_rfl
  | fork l g b a =>
    rw [shorter,depth,depth]
    omega

theorem longer_le (i j : V) (t : Twig V K) (f : V → K) (R : Matrix V V K)
    (h : V) (pos : 0 ≤ u) :
    depth i j (longer f u R h t) ≤ depth i j t + u := by
  cases t with
  | point | pair => exact le_add_of_nonneg_right pos
  | fork l g b a =>
    rw [longer,depth,depth]
    omega

theorem joint_add (z : Arbor.Change P x L d u) (i j : V) :
    joint (stage P.mate x d u) i j ≤ joint x i j + u := by
  have t := z.time.positive.le
  change (if rename x d i = rename x d j then depth i j
    (replace P.mate x d u (rename x d i)) else 0) ≤ _
  split
  case isFalse => exact add_nonneg (joint_nonneg ..) t
  rename_i r
  have a := z.rename_iff.mp r
  rw [replace,z.same (z.rename_group i)]
  have k (e : d.mode i ≠ .full) : rename x d i = x.m i := if_neg e
  cases v : d.mode i with
  | off =>
    have s : d.mode i ≠ .full := by rw [v]; decide
    rw [k s,joint,if_pos (z.single s a)]
    exact le_add_of_nonneg_right t
  | pin =>
    have s : d.mode i ≠ .full := by rw [v]; decide
    rw [k s,joint,if_pos (z.single s a)]
    exact (shorter_le i j _ t).trans (le_add_of_nonneg_right t)
  | full =>
    rw [show rename x d i = d.group i from if_pos v]
    simp only
    split
    · rw [depth,max_eq_right t,add_comm u]
      exact le_rfl
    rename_i h
    have g (k : V) (w : d.group k = d.group i) : x.m k = x.m (d.group i) :=
      by_contra fun n => h ⟨k,w,n⟩
    have b := (z.old_region (z.fixed i) (.inl (by rw [rename,if_pos v];exact h))).1
    rw [show rename x d i = d.group i from if_pos v] at b
    have c := (g i rfl).trans b
    rw [joint,if_pos ((g i rfl).trans (g j a.symm).symm),c]
    exact longer_le i j _ _ _ _ t

theorem advance_le (z : Arbor.Change P x L d u) (i j : V) :
    joint (advance P.mate x d u) i j ≤ joint x i j + u := by
  rw [advance,release_joint z.pending]
  exact joint_add z i j


end
end FastLDMI.Meter
