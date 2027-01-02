import NR53.ReachSilent

/-! A recorded pivot is exactly the next factor for the inverse carried by the paid run. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Wedge
open Matrix Finset Module Skew
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "P" => (I → F) × Dual F (I → F)
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)

namespace Spin
variable {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}

variable [DecidableEq I] {p s q t u d : I → ℤ} {w b : ℤ} {x y : Ext F (I → F)}
  {i j k a : I} {l : ℤ} {X Y : List I} {v : I → F}
  {T U : Ext F (I → F) →ₗ[F] Ext F (I → F)}
  {A : Form F (I → F)} {L : Set I}
variable [Fintype I] {M N : Submodule F (Ext F (I → F))}
  {G R : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
variable {p' s' q' t' : I → ℤ}
variable {J : Set I}
variable {b' w' : ℤ}
variable {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Z Z' : List I}
variable {h : v j = 1} {δ : I → F} {P₀ Q₀ P₁ : FamilyOut F I}
  {D₀ D₁ : Set (Ext F (I → F))}
variable {Q₁ : FamilyOut F I} {π π' : I → ℤ}
  {z z' : Ext F (I → F)}
variable {α β : Structure I} {r : Bool}
variable {W : List I} {K H : Form F (I → F)}
variable {C Z₀ Z₁ : Form F (I → F)} {ρ : I → I → Prop}
variable {f : Dual F (I → F)} {M₀ M₁ : (I → F) ≃ₗ[F] (I → F)}

open Replace.Adaptive
variable [DecidableEq F] {o o' : ℕ} {Δ : Set I}
open scoped Classical
variable {σ : Session F I}

omit [DecidableEq F] in
theorem lift_mat (A : Form F V) (j : I) (v : I → F) (g : v j = 1) :
    mat (liftAt A j v g) = (shear j v g).toLinearMap := by
  apply LinearMap.ext
  intro x
  change (vac (push (shear j v g).toLinearMap (A.C 1)))⁻¹ •
    firstVec (push (shear j v g).toLinearMap (A.C (gen F x))) = _
  rw [Form.one,map_one,map_one,inv_one,one_smul,Form.atom,push_gen,first_atom]

set_option maxHeartbeats 1200000 in
theorem Shifted.observed (c : Shifted α π p s P₀ A₀ w b x Z q P₁ A₁ B E X)
    (g : Spin A₀)
    (pre : Spin C₀) (co : Confined C₀ J) (dis : Disjoint J α.zone)
    (sh : σ.Shows o (C₀.trans A₁))
    (charge : ∀ i ∈ α.zone, σ.charge o i = q i)
    (req : ReadyAt σ Δ o α.zone π p s l j v (A₀.trans (liftAt A j v h)))
    (sel : Exactly Δ α.zone Z)
    (u : LocalStep A v h B E.toLinearMap X Y p s q (twist Z s) k)
    (j₀ : vac (reform A v h B X Y 1) ≠ 0) (pos : 0 < l)
    (remote : Remote (reform A v h B X Y) α.zone) (hk : k ∈ α.zone) :
    let M := middle u.spin j₀
    ∃ (a : I) (r : PivotAt M q (twist Z s) (twist Y p) (twist Y s) a k l),
      let N := A₁.trans (liftAt (form (reform A v h B X Y)) a (PivotAt.rho M q a k l) r.self)
      WrittenAt σ o α.zone (twist Z π) q (twist Z s) l a (PivotAt.rho M q a k l) N ∧
      σ.Shows (o+1) (C₀.trans N) := by
  obtain ⟨L,V₀,hOp⟩ := sh
  have dl := c.link.direct g c.build.operator u.boundary j₀
  obtain ⟨goal,z,m₀,z₀,w⟩ := req.wanted Z c.link.nodup sel dl.1
  obtain ⟨l₀,l₁,y⟩ := dl.raw m₀ z₀
  have raw : ∃ r : F, r ≠ 0 ∧ ∀ i, σ.input o i =
      r * mat (reform A v h B X Y) (L (axis F i)) k := by
    refine ⟨l₀,l₁,fun i => ?_⟩
    have h₁ : L (axis F i) = mat A₁ (mat C₀ (axis F i)) := by
      change L.toLinearMap _ = _
      rw [V₀,unit_mat pre co.one];rfl
    rw [w i,y i,h₁,ahead co dis c.link.fresh c.build.operator remote hk]
    rfl
  have eq := goal.trans (c.endpoint u).1.symm
  obtain ⟨a,r,R,_,fav,kout,vec,step⟩ := Replace.updated σ.done.1 req.valid hOp u.spin j₀
    u.filters u.total (odd_twist _ u.odd) pos
    (fun i h => charge i (by by_contra d; exact h (remote.column d hk))) eq req.time raw
  refine ⟨a,r,⟨req.valid,req.zone,req.time,eq.trans r.price.symm,charge,kout,?_,?_⟩,
    L.trans r.pivotMap,?_,step⟩
  · funext i
    rw [Session.vector,vec i,sub_sub_cancel]
  · intro i e f
    apply fav i
    refine ⟨r.flag,e.trans r.price,?_,r.pos⟩
    rw [PivotAt.rho] at f
    split at f
    · exact fun h => f (by rw [h,zero_div])
    · exact (f rfl).elim
  · change r.pivotMap.toLinearMap.comp L.toLinearMap =
      mat ((C₀.trans A₁).trans (liftAt _ _ _ _))
    rw [V₀,unit_mat (pre.chain c.build.operator)
      (by rw [LinearEquiv.trans_apply,co.one,c.link.fresh.one]),lift_mat]
    rfl

end Spin

end NR53.Wedge
