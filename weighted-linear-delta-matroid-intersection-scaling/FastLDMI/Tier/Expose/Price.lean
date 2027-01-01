import FastLDMI.Tier.Expose.Walk

/-! # Filtrations and stationary real fans -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Expose
open Polar Bundle Arbor Motion Port Sectional Traverse
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
  [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
  {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
  {X A B : Matrix V V K} {x y : Traverse.State V K} {c d : V → Prop} {h i j : V}
  {q : V → ℤ} {e : U → V} {C D J : Finset V}
  {m n a b s R : ℕ} {δ l : ℤ} {s₀ : Traverse.Entry V K}
  {v : Axis V} {u : Store V K} {z : Traverse.View V K} {f : V → K}
  {c₀ : V → Twig V K} {u₀ : Bed V K} {es : List (Traverse.Entry V K)}
  {g k τ : V → V} {T : Balance.Agenda V} {ξ : WeakPrice.Base V K}


theorem lower_q (t : x.m i = h) : (descend x h l z).q i = z.below.q i := if_pos t

theorem higher_q (t : x.m i ≠ h) : (descend x h l z).q i = x.q i := if_neg t

namespace Opens
variable (o : Opens s a b P x L h l z N)
include o

theorem adjusted : x.q = raised (x.part h) h l (descend x h l z).q := by
  classical
  ext i
  by_cases t : x.m i = h
  · rw [raised,Sectional.extend,if_pos (show x.part h i from t),grow,lower_q t]
    exact o.link.prices _ t
  rw [raised,Sectional.extend,if_neg (show ¬x.part h i from t),higher_q t]

theorem stationary : Weak.Stationary P.mate (F (write x h l z)) := by
  have off {i : V} (p : P.mate i = i) : x.m i ≠ h := fun u => o.link.ordinary i u p
  have dif {i : V} (p : P.mate i = i) : i ≠ h := fun e => off p (by rw [e,o.opened.fixed])
  rw [F,o.hub,fan]
  constructor
  · intro i p j
    rw [updateRow_ne (dif p)]
  intro i p j
  by_cases u : j = h
  · subst j
    rw [updateRow_self,one_apply,if_neg (dif p).symm]
    exact if_neg (off p)
  rw [updateRow_ne u]

theorem filtered :
    Respects (descend x h l z).q (descend x h l z).q (F (write x h l z)) := by
  intro i j n
  rw [F,o.hub,fan] at n
  by_cases u : i = h
  · subst i
    rw [updateRow_self] at n
    have t : x.m j = h := by_contra fun p => n (if_neg p)
    rw [lower_q t,lower_q o.opened.fixed]
    exact o.link.ready.2 _ t (by rwa [← show (write x h l z).item.row j = z.row j from if_pos t])
  rw [updateRow_ne u] at n
  exact Respects.one _ n

theorem contacts :
    Respects (-(descend x h l z).q) (descend x h l z).q (contact (write x h l z)) := by
  intro i j n
  rw [local_contact] at n
  split at n
  next v =>
    rw [Pi.neg_apply,lower_q v.1,lower_q v.2]
    exact o.link.low.price _ _ v.1 v.2 n
  contradiction

theorem border : Between (descend x h l z).m (contact (write x h l z)) := by
  intro i j k
  rw [local_contact]
  split
  next v =>
    rw [new_m v.1,new_m v.2] at k
    exact by_contra fun n => o.link.low.border _ _ v.1 v.2 n k
  rfl

theorem alt : Alt (contact (write x h l z)) := by
  constructor
  · intro i
    rw [local_contact]
    split
    next v => exact o.link.low.diag i v.1
    rfl
  intro i j
  rw [local_contact,local_contact]
  by_cases t : x.m i = h ∧ x.m j = h
  · rw [if_pos t,if_pos t.symm];exact o.link.low.skew _ _ t.1 t.2
  rw [if_neg t,if_neg (fun b => t b.symm),neg_zero]

end Opens
end
end FastLDMI.Tier.Expose
