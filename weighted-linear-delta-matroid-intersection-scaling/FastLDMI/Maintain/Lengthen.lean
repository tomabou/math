import FastLDMI.Maintain.Fill

/-! # A full single component needs no new vertex -/
open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arbor
open Polar Motion
noncomputable section
variable {V K : Type} [Field K] [DecidableEq V] [Fintype V]
  {P : Input V K} {h i j : V} {L M R J : Matrix V V K}
  {C : V → Prop} {g : V → K} {x : Store V K} {u : ℤ} {d : Decision V K}

theorem Retouch.point (y : Retouch C h g M L)
    (p : OrdinaryPoint P C h L) (one : g h = 1) : OrdinaryPoint P C h M := by
  classical
  refine ⟨p.singleton,p.fixed,?_⟩
  let k : Subtype C := ⟨h,p.member⟩
  have a := y (Span.subtype C) k rfl
  rw [p.linear (Span.subtype C),Matrix.mul_one] at a
  have b := congrFun (congrFun a k) k
  rw [fan,updateRow_self] at b
  exact b.trans one

theorem Retouch.pair (y : Retouch C h g M L) {q : V → ℤ}
    (p : Pair P C h q L R J) (one : g h = 1)
    (v : C i) (w : C j) :
    M i j = if i = h then R h j + g (P.mate h) * R (P.mate h) j else R i j := by
  classical
  let k : Subtype C := ⟨h,p.hub⟩
  let b : Subtype C := ⟨P.mate h,p.partner⟩
  let e : Subtype C → V := Subtype.val
  let a := Span.subtype C
  have m := congrFun (congrFun (y a k rfl) ⟨i,v⟩) ⟨j,w⟩
  by_cases t : i = h
  · subst i
    rw [if_pos rfl,← p.read h _ p.hub w,← p.read _ _ p.partner w]
    change M h j = (fan k (g ∘ e) * L.submatrix e e) k ⟨j,w⟩ at m
    rw [Matrix.mul_apply,← p.all a (k := k) (a := b) rfl rfl,
      sum_pair (p.separate (k := k) (a := b) (e := e) rfl rfl),fan,updateRow_self] at m
    simpa only [Function.comp_apply,k,b,e,submatrix_apply,one,one_mul] using m
  rw [if_neg t,← p.read _ _ v w]
  have z : (⟨i,v⟩ : Subtype C) ≠ k := fun d => t (congrArg Subtype.val d)
  refine m.trans ?_
  change (fan k (g ∘ e) * L.submatrix e e) ⟨i,v⟩ ⟨j,w⟩ = _
  rw [Matrix.mul_apply,fan,updateRow_ne z]
  exact congrFun (congrFun (Matrix.one_mul (L.submatrix e e)) ⟨i,v⟩) ⟨j,w⟩

namespace Change
variable (z : Arbor.Change P x L d u)
include z

theorem lengthen (p : d.mode h = .full) (w : d.group h = h)
    (m : x.m h = h) (eq : (fun i => x.m i = h) = Group d h) :
    Real P (Group d h) h (d.next x.m x.q u) (d.forward * L)
      (longer d.row u (revise P.mate x d) h (x.nodes h)) := by
  have a := z.seed p w
  have v : Retouch (Group d h) h d.row (d.forward * L) L :=
    z.consistent.retouch a.normalized _
  have old := z.node m
  rw [eq] at old
  cases e : x.nodes h with
  | point =>
    rw [e] at old; obtain ⟨b⟩ := old
    exact .point (v.point b a.normalized)
  | pair R J =>
    rw [e] at old; cases old with
    | pair b =>
      refine .pair (b.retouch z.alt v a.normalized (z.shift_full p w) ?_)
      intro i j g k
      have s : x.m i = h := by change (fun r => x.m r = h) i; rw [eq]; exact g
      rw [v.pair b a.normalized g k,revise,of_apply,s,e]
      by_cases r : i = h
      · subst i; simp
      simp [r,Ne.symm r]
  | fork l f y b =>
    rw [e] at old; cases old with
    | fork r kids =>
      have t : ∀ i, Group d h i → d.row i ≠ 0 → x.q h ≤ x.q i :=
        fun i v n => (a.level i v n).le
      exact .fork (r.retouch v a.normalized t (z.shift_full p w)
        (add_pos r.positive z.time.positive)) kids

end Change
end
end FastLDMI.Arbor
