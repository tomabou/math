import FastLDMI.Maintain.Restrict

/-! # The materialized layer after branch openings -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Bundle Motion
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {h i j : V} {L M : Matrix V V K}
  {x y : Store V K} {f : V → K} {d : Decision V K} {u : ℤ}

namespace Pending
variable (p : Pending P x L)
include p

theorem within (a : below x i = some (y,f)) (t : x.m j = x.m i)
    (w : ((undo x).forward * L) i j ≠ 0) : y.m i = y.m j := by
  obtain ⟨M,b,n,_,q,v⟩ := p.opened a
  rw [(p.recover_agrees a n v q).2 _ _ rfl t] at w
  exact b.block _ _ rfl t w

theorem block_out : LocalTo (scatter x) ((undo x).forward * L) := by
  intro i j n
  have t := (p.local_undo n).symm
  cases a : below x i with
  | none => simp [scatter,below_eq t,t,a]
  | some w =>
    obtain ⟨y,f⟩ := w
    rw [p.scatter_on a rfl,p.scatter_on a t]; exact p.within a t n

theorem contact_in (a : below x i = some (y,f)) (t : x.m j = x.m i) :
    y.B i j = exterior (scatter x) ((undo x).forward * L) P.mat i j := by
  obtain ⟨M,b,n,_,_,v⟩ := p.opened a
  let C := fun j => x.m j = x.m i
  let e := (Subtype.val : Subtype C → V)
  have eq : (scatter x ∘ e) = y.m ∘ e := funext fun v => p.scatter_on a v.property
  have k : (exterior (scatter x) ((undo x).forward * L) P.mat).submatrix e e =
      y.B.submatrix e e := by
    rw [sub_exterior (p.local_undo.border (x.m i)) p.unit_out (Span.subtype C),eq,
      p.retract (Span.subtype C) a n v]
    exact (b.contact (Span.subtype C)).symm
  exact congrFun (congrFun k.symm ⟨i,rfl⟩) ⟨j,t⟩

theorem contact_out : reload x = exterior (scatter x) ((undo x).forward * L) P.mat := by
  ext i j
  rw [reload,of_apply]
  by_cases t : x.m i = x.m j
  · rw [if_pos t]
    cases a : below x i with
    | none =>
      have k : scatter x i = scatter x j := by simp [scatter,below_eq t.symm,t.symm,a]
      rw [exterior,of_apply,if_pos k]
    | some w =>
      obtain ⟨y,f⟩ := w
      rw [← p.contact_in a t.symm]
      obtain ⟨_,b,_⟩ := p.opened a
      dsimp only [decoded]
      split
      · exact (b.between rfl t.symm (by assumption)).symm
      rfl
  rw [if_neg t,exterior,of_apply,if_neg (p.apart t),p.undo_ok.update]
  apply p.undo_ok.congr t
  intro i j n
  rw [p.contact,exterior,of_apply,if_neg (show x.m i ≠ x.m j from n)]

theorem price_out : Respects (-x.q) x.q (reload x) := by
  intro i j n
  rw [reload,of_apply] at n
  split at n
  · rename_i t
    cases a : below x i with
    | none => simp [a] at n
    | some w =>
      obtain ⟨y,f⟩ := w
      obtain ⟨M,b,_,_,q,_⟩ := p.opened a
      simp only [a,decoded] at n
      split at n
      · contradiction
      rw [Pi.neg_apply,q i rfl,q j t.symm]
      exact b.price _ _ rfl t.symm n
  exact (p.allowed.transpose.mul p.price).mul p.allowed n

theorem finish (a : Alt P.mat) : Forest P All (release x) ((undo x).forward * L) :=
  Forest.of_all a p.fixed_out p.block_out p.unit_out p.contact_out p.price_out p.released

end Pending

def advance (mate : V → V) (x : Store V K) (d : Decision V K) (u : ℤ) :=
  release (stage mate x d u)

def basisAfter (mate : V → V) (x : Store V K) (d : Decision V K) (u : ℤ)
    (L : Matrix V V K) := (undo (stage mate x d u)).forward * (d.forward * L)

theorem Change.advance (z : Arbor.Change P x L d u) :
    Forest P All (Arbor.advance P.mate x d u) (basisAfter P.mate x d u L) :=
  z.pending.finish z.alt

end
end FastLDMI.Arbor
