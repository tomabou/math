import FastLDMI.Prefer.Plan

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Prefer
open Polar Arbor Unroll Replay MM MM.Schur TimeSplit Response
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {n k : ℕ} {P Q : Input V K} {D : Finset V} {s : Fin k → Event V K}
  {e : V ≃ Fin n} {R : Matrix (Fin k) V K} {w : Path P D s}
  {o : Adapt.Output K k n} {t : ℕ}
theorem clipped {s : Event V K} {L N : Matrix V V K} {q : V → ℤ} {p : V → K} {g : Action V K}
    (a : Answer P D s L p) (u : IsUnit N.det) (l : Borderless (fun i => i ∈ s.scope) N)
    (m : Pivots q (p ᵥ* N⁻¹) g.hub)
    (r : g.row = trimFan q g.hub s.len (divided g.hub (p ᵥ* N⁻¹))) :
    Clip.Correct P D s g L N q := by
  let f := divided g.hub (p ᵥ* N⁻¹)
  have b := a.correct (g:=⟨g.hub,f⟩) u l m rfl
  refine ⟨b.hub,fun i n => b.row i ?_,?_⟩
  · exact fun t => n (r.symm ▸ trim_zero q g.hub s.len t)
  intro U _ _ e w i j k t
  obtain ⟨z,c,y,d,h,v⟩ := b.read w i j k t
  refine ⟨z,c,y,d,h,?_⟩
  dsimp only at v ⊢
  rw [r,← t]
  unfold f at v
  rw [← t] at v
  ext a
  simp only [Function.comp_apply,trimFan,w.inj.eq_iff]
  split
  · exact congrFun v a
  rfl

namespace Plan
variable (a : Plan Q w e R o)
include a

theorem normalized (i : Fin k) : (acts e o i).row (acts e o i).hub = 1 := by
  rw [a.row]; exact trim_unit _ _ (a.pivot i).ready.unit

theorem unit (h : t ≤ k) : IsUnit (basis w e o t).det := by
  induction t with
  | zero => exact (leaves w a.swap).invertible
  | succ t ih =>
    rw [step _ _ _ (⟨t,h⟩ : Fin k),det_mul]
    exact (fan_unit (a.normalized _)).mul (ih (by omega))

theorem local_after (i : Fin k)
    (b : LocalTo (w.x i).m (basis w e o i)) :
    Clip.Correct P D (s i) (acts e o i) (w.L (i.val+1)) (basis w e o i) (prices w e o i) :=
  clipped (a.answers i) (a.unit i.isLt.le) (new_local w i le_rfl b) (a.pivot i) (a.row i)

theorem block (h : t ≤ k) : LocalTo (w.x t).m (basis w e o t) := by
  induction t with
  | zero => exact (leaves w a.swap).block
  | succ t ih =>
    let i : Fin k := ⟨t,h⟩
    have b := ih (Nat.le_of_succ_le h)
    have c := a.local_after i b
    rw [step w e o i]
    apply LocalTo.mul _ (show LocalTo (w.x (i.val+1)).m (basis w e o i) from
      fun _ _ z => (w.step i).finer (b z))
    intro j k g
    by_cases v : j = (acts e o i).hub
    · subst j
      rw [fan,updateRow_self] at g
      exact w.together c.hub (c.row _ g)
    rw [fan,updateRow_ne v,one_apply] at g
    split at g
    · congr 1
    contradiction

theorem correct (i : Fin k) :
    Clip.Correct P D (s i) (acts e o i) (w.L (i.val+1)) (basis w e o i) (prices w e o i) :=
  a.local_after i (a.block i.isLt.le)


theorem schedule : Fold.Schedule w Q (acts e o) (prices w e o) (basis w e o) := by
  refine ⟨a.swap,rfl,?_,a.price,step w e o,a.correct,?_⟩
  · ext j
    simp [prices,Adapt.prices,Adapt.trace,Response.initial,Response.began,Ground.bottom,Ground.low]
  intro i j
  change (acts e o i).row j ≠ 0 → prices w e o i j ≤
    prices w e o i (acts e o i).hub + 2*(s i).len
  have r := (w.step i).length
  rw [a.row]
  exact trim_upper (by omega)
end Plan

end
end FastLDMI.Prefer
