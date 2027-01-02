import NR15.Tier.SvMask
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Radius
open NR53 NR53.Wedge NR53.Wedge.Spin Matrix Skew Finset Module Classical
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "V" => I → F
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "P" => (I → F) × Dual F (I → F)
local notation "Endo" => Module.End F ((I → F) × Dual F (I → F))
variable {x y : Ext F (I → F)} {u v : (I → F)} {p q r : (I → F) × Dual F (I → F)} {a b c : I} {h : (I → F) →ₗ[F] F}
  {B E : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {M N : Module.End F ((I → F) × Dual F (I → F))} {s t w : I → ℤ} {l d : ℤ} {A : Form F (I → F)}
  {L J : Set I}

variable {i j k : Dir I} {f : Ext F (I → F) →ₗ[F] F}
variable {S T : Set (Ext F (I → F))}
variable {M' N' : Module.End F ((I → F) × Dual F (I → F))} {e : ℤ}

theorem Guard.project (g : Guard LinearMap.id x) (o : OnAxes L x) : Guard (proj L) x := by
  intro p f e
  have z : (proj L p).1 = p.1 := by
    funext a
    change coef (proj L p) (a,true) = coef p (a,true)
    rw [coef_proj]
    by_cases u : a ∈ L
    · exact ite_eq_left u
    rw [ite_eq_right u]
    have t := e (0,coord F a)
    have k : cut (coord F a) x = 0 := by
      rw [o.cut_eq (g:=0) (by
        intro b m
        have q : b ≠ a := by rintro rfl; exact u m
        simp [coord,axis,q,q.symm])]
      simp
    simpa [cPair,coef,coord,act,k] using t.symm
  have w : cut (proj L p).2 x = cut p.2 x :=
    o.cut_eq (fun i m => (coef_proj L p (i,false)).trans (ite_eq_left m))
  rw [act,z,w]
  exact g p f e

theorem unit_gen (u : V) : Guard LinearMap.id (gen F u) := by
  intro p f e
  have d := cPair_ext (fun q => (e q).trans (cov_spec f (gen F u) q).symm)
  have a : p.1 = f 1 • u := by rw [d,cov_gen]
  have t : p.2 u = 0 := by simpa [act,cPair] using e (u,0)
  simp [act,a,CliffordAlgebra.contractLeft_ι,t]

theorem unit_focus (a : I) (x : D) : Guard LinearMap.id (focus a x) := by
  rw [← flip_twice a (focus a x),focus_flip]
  exact (unit_gen _).transport (flipped a) (fun _ => rfl)

theorem mask_star (m : a ∈ L) (k : x ∈ Submodule.span F (stars F a L)) : Guard (proj L) x := by
  have g := OnAxes.in_span k (fun _ h => on_star m h)
  have r : focus a x = x := by
    clear g
    induction k using Submodule.span_induction with
    | mem x t =>
      rcases t with rfl|⟨i,_,e,rfl⟩
      · exact focus_empty _
      simpa [term,word] using focus_pair (F:=F) a i a
    | zero => exact map_zero _
    | add _ _ _ _ h k => rw [map_add,h,k]
    | smul _ _ _ h => rw [map_smul,h]
  exact Guard.project (by simpa only [r] using unit_focus a x) g

end NR15.Radius
