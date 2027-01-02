import NR15.Tier.SvMark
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

variable {P₀ P₁ : FamilyOut F I} {α β : Spin.Structure I} {π : I → ℤ} {r₀ : Bool}

variable {Y : Set I} {g : Spin B} {g' : Spin E}

theorem Stamp.merge (h : Stamp Y L g s S d N) (u : Stamp Y J g' s T e N')
    (a : Disjoint L J) (l₁ : Scene S P₀ L) (l₂ : Scene T P₁ J) :
    Stamp Y (L∪J) (g.chain g') s (products S T) (max d e)
      (select d (max d e) N + select e (max d e) N') := by
  obtain ⟨x,m,b,_⟩ := h.choose (le_max_left d e)
  obtain ⟨y,n,c,_⟩ := u.choose (le_max_right d e)
  have t := h.nonneg
  have f := u.nonneg
  have w := shift_both h.inside u.inside a Y
  refine ⟨h.inside.join u.inside,by omega,?_,m.add n,?_,?_,h.major u a l₁ l₂⟩
  · rw [w];exact x.sum y
  · rintro _ ⟨x,k,y,v,rfl⟩
    apply Guard.plus
    · exact m.multiply (b _ k) (l₁.sits _ k) (l₂.sits _ v) a
    rw [l₂.center _ v]
    exact n.multiply (c _ v) (l₂.sits _ v) (l₁.sits _ k) a.symm
  intro z
  obtain ⟨p,q⟩ := h.dry (by omega)
  obtain ⟨p',q'⟩ := u.dry (by omega)
  have j : Disjoint (L ∩ Y) (J ∩ Y) := a.mono Set.inter_subset_left Set.inter_subset_left
  rw [w,p,p',Set.union_inter_distrib_right,proj_both j,show max d e = d by omega,select_id,
    show e = d by omega,select_id,q,q']
  exact ⟨rfl,rfl⟩

theorem proj_spur (l : ∃ i ∈ L ∩ Y, ∃ j ∈ L ∩ Y, i ≠ j) :
    Spur (proj (L∩Y)) L S := by
  obtain ⟨i,h,j,g,e⟩ := l
  refine ⟨i,j,h.1,g.1,e,?_⟩
  intro f z x t
  have r (a) (b : a ∈ L ∩ Y) : (cov f x).1 a = 0 := by
    have q := coef_proj (L∩Y) (cov f x) (a,true)
    rw [z _ t,coef_zero,ite_eq_left b] at q
    exact q.symm
  exact ⟨r i h,r j g⟩

theorem proj_other (l : ∃ i ∈ L \ Y, ∃ j ∈ L \ Y, i ≠ j) :
    Spur ((LinearMap.id:Endo)-proj (L∩Y)) L S := by
  obtain ⟨i,h,j,g,e⟩ := l
  refine ⟨i,j,h.1,g.1,e,?_⟩
  intro f z x t
  have r (a) (b : a ∈ L \ Y) : (cov f x).1 a = 0 := by
    have q := coef_proj (L∩Y) (cov f x) (a,true)
    have k : cov f x = proj (L∩Y) (cov f x) := sub_eq_zero.mp (z _ t)
    exact (congrArg (fun p => coef p (a,true)) k).trans
      (q.trans (ite_eq_right (fun u => b.2 u.2)))
  exact ⟨r i h,r j g⟩

theorem Stamp.live (h : Stamp Y α.zone g s S d N) (u : Built r₀ α π s t P₀ B)
    (p : Paired Y α) (m : Divides Y α.zone) : Spur N α.zone S ∧ Rigid N α.zone S := by
  rcases h.nonneg.eq_or_lt with k|k
  · obtain ⟨l,l'⟩ := divide_axes u p m
    rw [(h.dry k.symm).2]
    exact ⟨proj_spur l,Or.inr ⟨proj_proj _,proj_other l'⟩⟩
  exact ⟨(h.wet k).spur,Or.inl (h.wet k).nil⟩

end NR15.Radius
