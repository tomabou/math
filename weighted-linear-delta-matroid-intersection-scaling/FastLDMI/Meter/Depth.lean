import FastLDMI.Grove.Pending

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

omit [Fintype V] [Field K] in
theorem diag (i : V) (t : Twig V K) : depth i i t = (t.altitude i : ℤ) := by
  induction t with
  | point | pair => simp [depth,Twig.altitude]
  | fork l f b a ih =>
    simp [depth,Twig.altitude,ih,Int.toNat_of_nonneg,max_comm]

omit [Fintype V] [Field K] in
theorem cap (i j : V) (t : Twig V K) : depth i j t ≤ depth i i t := by
  induction t with
  | point | pair => simp [depth]
  | fork l f b a ih =>
    rw [depth,depth,if_pos (rfl : b.m i = b.m i)]
    apply add_le_add_right
    split
    · exact ih _
    exact depth_nonneg .. 

theorem height (x : Store V K) (i : V) : joint x i i = (x.heightAt i : ℤ) := by
  simp [joint,Store.heightAt,diag]

theorem highest (x : Store V K) (i j : V) : joint x i j ≤ joint x i i := by
  rw [joint,joint,if_pos (rfl : x.m i = x.m i)]
  split
  · exact cap ..
  exact depth_nonneg ..

theorem release_joint (z : Pending P x L) (i j : V) :
    joint (release x) i j = joint x i j := by
  change (if scatter x i = scatter x j then depth i j (recover x (scatter x i)) else 0) = _
  rw [joint]
  by_cases r : x.m i = x.m j
  · have h := below_eq (z.same i)
    rw [if_pos r,recover,h]
    simp only [scatter,← below_eq r]
    unfold below
    cases w : x.nodes (x.m i) with
    | point | pair => simp [packet,w,← r,depth]
    | fork l f b a =>
      by_cases k : l = 0
      · subst l; simp [packet,depth]
      simp only [packet,if_neg k,if_pos r,w]
  rw [if_neg r,if_neg (z.apart r)]


end
end FastLDMI.Meter
