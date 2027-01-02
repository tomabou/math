import NR15.Tier.BmPrices
import NR53.WideLabEveryProgram
import NR53.MaskWedge
import NR53.UseGather
import NR53.AxisJoin

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew
variable {F I : Type} [Field F] [Fintype I] [DecidableEq I]
local notation "D" => Ext F (I → F)
local notation "Op" => Ext F (I → F) ≃ₗ[F] Ext F (I → F)
local notation "Iso" => (I → F) ≃ₗ[F] (I → F)
variable {p s q t : I → ℤ} {L : Set I} {a b i j k : I}
  {w d l : ℤ} {x y : Ext F (I → F)}
  {B G C H : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {A Z : Form F (I → F)}
  {v : I → F} {P : FamilyOut F I}
variable {X Y : List I} {E T R U : Ext F (I → F) ≃ₗ[F] Ext F (I → F)} {h : v a = 1}
  {δ : I → F}
variable {ρ ρ' φ : I → I} {α β : Upper I} {r : Bool} {π σ π' σ' p' s' u t' : I → ℤ}
  {J Ω Ω' : Set I} {γ ξ γ' ξ' : ℤ} {Z₀ Z₁ : List I}
  {A₀ A₁ C₀ C₁ : Ext F (I → F) ≃ₗ[F] Ext F (I → F)}
  {Q P' Q' : FamilyOut F I}
variable {Δ Δ' : Set I} {z z' : Ext F (I → F)} {K : Form F (I → F)}
open Wedge.Recover

variable {V₀ R₀ : Type} {Θ : V₀ → Tagged F I I} {χ : R₀ → Tagged F I I}
  {S₀ S₁ : Set V₀} {S₂ : Set R₀}
  {J₀ J₁ : Finset I} {j₀ : V₀}

def Checked (Θ : V₀ → Tagged F I I) (S : Set V₀) :=
  ∀ i ∈ S, ∀ ⦃J w b x y⦄, Θ i J w b x y → ∀ z, z*x = x*z ∧ z*y = y*z

theorem check_tags (o : ∀ i, s i % 2 = 1)
    (g : ∀ i ∈ S₀, ∃ U, Realizes p s (forget (Θ i)) U) : Checked Θ S₀ := by
  intro i h J w b x y u z
  obtain ⟨_,e⟩ := g _ h
  obtain ⟨m,r⟩ := e.bound ⟨_,u⟩
  exact ⟨m.central o r z,m.tight_weight.central o r z⟩

omit [Fintype I] in
theorem divide_tags (h : Use Θ S₀ J₀ w d x y) (T : Set V₀) (r : Checked Θ S₀) :
    ∃ J₁ w₁ b₁ J₂ w₂ b₂ x₁ y₁ x₂ y₂,
      Use Θ (S₀ ∩ T) J₁ w₁ b₁ x₁ y₁ ∧ Use Θ (S₀ \ T) J₂ w₂ b₂ x₂ y₂ ∧
      J₀ = J₁ ∪ J₂ ∧ w = w₁+w₂ ∧ d = b₁+b₂ ∧ x = x₁*x₂ ∧ y = y₁*y₂ := by
  induction h with
  | empty => exact ⟨_,_,_,_,_,_,_,_,_,_,.empty _,.empty _,by simp,by simp,by simp,by simp,by simp⟩
  | @take S i w b u d x y z t J K m q _ ih =>
    obtain ⟨J₁,l,a,J₂,k,f,c,e,g,j,v,h,rfl,rfl,rfl,rfl,rfl⟩ := ih (fun i r₀ => r i r₀.1)
    by_cases z : i ∈ T
    · exact ⟨_,_,_,_,_,_,_,_,_,_,.take ⟨m,z⟩ q (v.weaken (by grind)),h.weaken (by grind),
        (Finset.union_assoc _ _ _).symm,(add_assoc _ _ _).symm,(add_assoc _ _ _).symm,
        (mul_assoc _ _ _).symm,(mul_assoc _ _ _).symm⟩
    · refine ⟨_,_,_,_,_,_,_,_,_,_,v.weaken (by grind),.take ⟨m,z⟩ q (h.weaken (by grind)),
        by rw [Finset.union_left_comm],by omega,by omega,?_,?_⟩
      · rw [← mul_assoc,← mul_assoc,(r i m q c).1]
      · rw [← mul_assoc,← mul_assoc,(r i m q e).2]

/-- The exposed pieces span exactly the original family. Their tagged
words carry disjoint physical labels before applying the local basis. -/
structure Glued (Θ : V₀ → Tagged F I I) (S : Set V₀)
    (L : Set I) (A₀ : Op) (P : FamilyOut F I) : Prop where
  sound : ∀ ⦃J w d x y⦄, Use Θ S J w d x y → physical L A₀ P J w d x y
  full : ∀ ⦃w d x y⦄, P w d x y → Join (fun i => forget (Θ i)) S w d x y

namespace Glued

theorem joined (h : Glued Θ S₀ L A₀ P) : Join (fun i => forget (Θ i)) S₀ = P := by
  funext w d x y
  refine propext ⟨fun e => ?_,fun e => h.full e⟩
  obtain ⟨_,u⟩ := rejoin e
  exact (h.sound u).1

theorem void : Glued Θ ∅ ∅ (LinearEquiv.refl _ _) (neutral F I) := by
  constructor
  · intro J w d x y v
    cases v with
    | empty =>
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,[],List.nodup_nil,by simp,by simp [footprint],
        fun _ => (mul_one _).trans (one_mul _).symm,rfl⟩
    | take e => cases e
  · rintro _ _ _ _ ⟨rfl,rfl,rfl,rfl⟩
    exact .empty _

theorem single (u : Θ j₀ = physical L A₀ P) (e : Θ j₀ ∅ 0 0 1 1)
    (b : forget (Θ j₀) = P) : Glued Θ {j₀} L A₀ P := by
  constructor
  · intro J w d x y v
    rw [← u]
    cases v with
    | empty => exact e
    | @take _ i _ _ _ _ _ _ _ _ _ _ h a t =>
      rw [Set.mem_singleton_iff] at h
      subst i
      cases t with
      | empty => simpa using a
      | take h => simp at h
  · intro w d x y v
    rw [← b] at v
    simpa only [add_zero,mul_one] using
      (Join.take (P:=fun j => forget (Θ j)) (Set.mem_singleton j₀) v (.empty _))

theorem merge (g : Glued Θ S₀ L A₀ P) (h : Glued Θ S₁ J A₁ Q)
    (r₀ : Confined A₀ L) (r₁ : Confined A₁ J)
    (m : Disjoint L J) (d : Disjoint S₀ S₁) (e : Checked Θ (S₀ ∪ S₁)) :
    Glued Θ (S₀ ∪ S₁) (L ∪ J) (A₀.trans A₁) (combine P Q) := by
  constructor
  · intro J₀ w b x y v
    have a := divide_tags v S₀ e
    rw [Set.union_inter_cancel_left,Set.union_sdiff_cancel_left (show S₀ ∩ S₁ ⊆ ∅ from fun _ u => (Set.disjoint_left.mp d u.1 u.2).elim)] at a
    obtain ⟨J₀,_,_,J₁,_,_,_,_,_,_,u,t,rfl,rfl,rfl,rfl,rfl⟩ := a
    obtain ⟨p,X,o⟩ := g.sound u
    obtain ⟨q,Y,l⟩ := h.sound t
    refine ⟨⟨_,_,_,_,_,_,_,_,p,q,rfl,rfl,rfl,rfl⟩,X++Y,?_⟩
    rw [footprint_union]
    exact o.merge l m r₀.inside r₀.remote r₁.remote
  · rintro _ _ _ _ ⟨_,_,_,_,_,_,_,_,p,q,rfl,rfl,rfl,rfl⟩
    exact (g.full p).attach (h.full q) d

theorem rename (g : Glued Θ S₀ L A₀ P) (f : V₀ → R₀) (r : R₀ → V₀)
    (m : ∀ i ∈ S₀, f i ∈ S₂ ∧ r (f i) = i ∧ Θ i = χ (f i))
    (d : ∀ j ∈ S₂, r j ∈ S₀ ∧ f (r j) = j) :
    Glued χ S₂ L A₀ P := by
  constructor
  · intro J w d₀ x y v
    apply g.sound
    have k (i) (h : i ∈ S₂) : χ i = Θ (r i) := by
      rw [(m _ (d _ h).1).2.2,(d _ h).2]
    have b (U : Set R₀) (l : U ⊆ S₂) : Set.InjOn r U :=
      fun i hi j hj t => (d _ (l hi)).2.symm.trans ((congrArg f t).trans (d _ (l hj)).2)
    suffices ∀ U ⊆ S₂, ∀ V, (∀ i ∈ U, r i ∈ V) →
        ∀ ⦃J w d x y⦄, Use χ U J w d x y → Use Θ V J w d x y by
      exact this _ (Set.Subset.refl _) _ (fun i h => (d i h).1) v
    intro U l V a J w e x y h
    induction h generalizing V with
    | empty => exact .empty _
    | @take S i _ _ _ _ _ _ _ _ _ _ h t _ ih =>
      rw [k _ (l h)] at t
      exact .take (a _ h) t (ih (Set.sdiff_subset.trans l) _
        fun j u => ⟨a j u.1,fun p => u.2 (b _ l u.1 h p)⟩)
  · have e : Join (fun i => forget (Θ i)) S₀ = Join (fun i => forget (χ i)) S₂ :=
      Join.names (f:=f) (g:=r)
        (fun i h => ⟨(m _ h).1,(m _ h).2.1,congrArg forget (m _ h).2.2⟩) d
    rw [g.joined] at e
    rw [e]
    exact fun _ _ _ _ h => h

end Glued
end NR53.Wedge.Spin.Deferred.Nested

