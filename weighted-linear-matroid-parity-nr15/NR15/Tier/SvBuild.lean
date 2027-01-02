import NR15.Tier.SvPush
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

theorem Stamp.high (h : Stamp Y α.zone g s S d N) (u : Built r₀ α π s t P₀ B)
    (p : Paired Y α) (m : Divides Y α.zone) (sc : Scene S P₀ α.zone)
    (pos : 0 < l) (aL : a ∈ α.zone) (allow : Allowed s t a v) (e : v a = 1)
    (legal : Legal s t A) (off : ∀ i ∉ α.zone, A.val (axis F i) = 0)
    (small : ∀ i ∉ α.zone, v i = 0)
    (all : Realizes (stretch s a l) t (installed P₀ s A a v) (stars F a α.zone)) :
    Stamp Y α.zone (g.chain (lift_spin A a v e)) (stretch s a l) ((peak s A a v) '' S)
      (d+2*l) (tip a (shift ((bright_spin s A e).chain (flipped a)) N)) := by
  have k := project_row s A e aL ((sc.peak aL all).span.trans all.span)
  obtain ⟨r,f⟩ := h.live u p m
  have w := k.moving r sc.joint f h.guarded
  have n := h.loc.high e s aL off small
  have y := h.nonneg
  refine ⟨h.inside.extend (Interior.lift e aL off small),by omega,?_,
    n.low.conj (Slice.flip aL),?_,by omega,?_⟩
  · rw [shift_chain g (lift_spin A a v e)]
    exact h.degree.up pos legal allow e
  · rintro _ ⟨x,z,rfl⟩
    exact (h.guarded _ z).high e A s
  exact fun _ => Spur.high e s A k w n (divide_other u p m a)

theorem plain : Spin (LinearEquiv.refl F D) := fun q => ⟨q,fun _ => rfl⟩

theorem inside_plain (L : Set I) : Interior (plain (F:=F)) L := by
  intro i _
  apply unique (B:=LinearEquiv.refl F D)
  intro x
  exact (pass plain _ _).symm

theorem build (b : Built r₀ α π s t P₀ B) (p : Paired Y α) :
    ∃ (g : Spin B) (S : Set D) (N : Endo),
    Scene S P₀ α.zone ∧ Stamp Y α.zone g s S (radius Y α) N := by
  induction b with
  | void =>
    exact ⟨plain,_,_,Scene.void,Stamp.unsplit (inside_plain _) Scene.void
      (fun h => h (Or.inl (Set.empty_subset _)))⟩
  | @pair i j π s t u q k =>
    have r := Scene.pair (F:=F) s t j i
    refine ⟨plain,_,_,r,Stamp.unsplit (inside_plain _) r ?_⟩
    change j ∈ Y ↔ i ∈ Y at p
    intro m
    by_cases e : j ∈ Y
    · exact m (Or.inl (by rintro x (rfl|w); exact e; change x = i at w; exact w.symm ▸ (p.mp e)))
    exact m (Or.inr (by simp [Structure.zone,e,mt p.mpr e]))
  | merge _ _ d l r =>
    obtain ⟨g,S,N,a,b⟩ := l p.1
    obtain ⟨u,T,M,c,e⟩ := r p.2
    exact ⟨_,_,_,a.merge c d,b.merge e d a c⟩
  | @raise α π s t P₀ A₀ l a v h A child pos held allow legal off small range all c =>
    obtain ⟨g,S,N,k,f⟩ := c p
    have sc := k.peak held (all _ pos)
    rw [radius]
    split
    next m => exact ⟨g.chain (lift_spin A _ _ h),_,_,sc,f.high child p m k pos held allow h legal off small (all _ pos)⟩
    next m => exact ⟨g.chain (lift_spin A _ _ h),_,_,sc,Stamp.unsplit (f.inside.extend (Interior.lift h held off small)) sc m⟩
  | adjust _ _ t c =>
    obtain ⟨g,S,N,k,f⟩ := c p
    exact ⟨g,S,N,k,f.adjust fun i m => (t i m).2.1⟩

end NR15.Radius
