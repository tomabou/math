import FastLDMI.Arms.TJ.Turn

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Arms.TJ
open Polar TF
noncomputable section
variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K] {h : V → V}
    {B : Matrix V V K} {s t u : Finset V} {r x y g : V → K}
    {X Y : Site V K} {P L R : List (Site V K)} {i j d : V} {n : ℕ}
    {F : Book V K n} {f : Site V K → V} {a : K}


namespace Turn
variable (b : Turn X d)
include b

omit [Fintype V] [DecidableEq V] in
theorem cross (c : Cross B X.zone s X.normal (B X.pivot)) :
    Cross B (pivotAt X d).zone s (pivotAt X d).normal (B (pivotAt X d).pivot) := by
  refine ⟨c.disjoint,?_⟩
  intro i n j m
  simp only [pivotAt,Pi.smul_apply,smul_eq_mul,c.entries _ b.mem _ m,c.entries _ n _ m]
  rw [mul_comm (X.normal d)⁻¹,mul_assoc,inv_mul_cancel_left₀ b.nz]

omit [DecidableEq V] in
theorem success : TF.Success h B (pivotAt X d) r t ↔ TF.Success h B X r t :=
  and_congr Iff.rfl b.test

omit [DecidableEq V] in
theorem maximal : TF.Maximal h B (pivotAt X d) r t ↔ TF.Maximal h B X r t := by
  unfold TF.Maximal
  simp only [b.success]

theorem rule (z : F.Rule h B X) : F.Rule h B (pivotAt X d) :=
  ⟨z.clean,b.active z.active,z.count,fun r u => mt b.hit_iff.mp (z.miss _ u),
    fun _ _ u => b.maximal.mpr (z.first _ _ u)⟩

end Turn

variable {G : I → Site V K} {U : Finset I}

theorem turn_survey (v : Survey h B s x G U)
    (u : ∀ i ∈ U, Turn (G i) (f (G i))) :
    Survey h B s x (turns f ∘ G) U := by
  have e (i) (m : i ∈ U) (y : V → K) :
      ((turns f ∘ G) i).off y ↔ (G i).off y :=
    (u _ m).off (v.active _ m).mem (v.active _ m).one
  refine ⟨⟨v.clean,v.sub,fun i m => (u i m).active (v.active _ m),v.disjoint,
    fun i m j n d _ a => (e j n _).mpr (v.orth i m j n d _ ((u i m).inside.mp a))⟩,
    fun i m => (e i m _).mpr (v.source i m),v.off,
    fun j n p i m _ a => v.vanish j n p i m _ ((u i m).inside.mp a),?_⟩
  intro r
  rw [v.exact]
  exact exists_congr fun i => and_congr_right fun m => not_congr (e i m r).symm

theorem turn_march (v : March h B s P t) (f : Site V K → V)
    (u : ∀ X ∈ P, Turn X (f X)) :
    March h B s (P.map (turns f)) t := by
  induction v with
  | nil => exact .nil _
  | cons w e c y ih =>
    have b := u _ (.head _)
    exact .cons (X := turns f _) (b.active w) e (b.cross c)
      (ih (fun _ m => u _ (.tail _ m)))


end
end FastLDMI.Arms.TJ
