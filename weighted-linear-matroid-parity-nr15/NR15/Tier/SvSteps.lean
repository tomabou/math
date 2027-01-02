import NR15.Tier.SvColor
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

theorem Local.more (h : Local M L) (u : L ⊆ J) : Local M J where
  sits p := (h.sits p).more u
  uses p q e := h.uses p q (fun _ m => e _ (u m))

theorem Interior.still (h : Interior g J) (d : Disjoint L J) (u : Within L p) :
    adj g p = p := by
  rw [expand p,map_sum]
  apply sum_congr rfl
  intro i _
  rw [map_smul]
  by_cases q : coef p i = 0
  · simp [q]
  rw [h _ (Set.disjoint_left.mp d (u i q))]

theorem Interior.apart (h : Interior g J) (d : Disjoint L J) (u : Local M L) :
    shift g M = M := by
  apply LinearMap.ext
  intro p
  obtain ⟨q,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj g) p
  rw [shift_adj,h.still d (u.sits _)]
  exact u.uses _ _ (fun _ k => (h.coords (Set.disjoint_left.mp d k) _).symm)

theorem shift_zero (g : Spin B) : shift g 0 = 0 := by simp [shift]

theorem shift_add (g : Spin B) (M N : Endo) :
    shift g (M+N) = shift g M + shift g N := by
  apply LinearMap.ext;intro p; simp [shift]

theorem shift_both (u : Interior g L) (v : Interior g' J) (d : Disjoint L J)
    (Y : Set I) :
    shift (g.chain g') (proj ((L ∪ J) ∩ Y)) =
    shift g (proj (L ∩ Y)) + shift g' (proj (J ∩ Y)) := by
  have k : Disjoint (L ∩ Y) (J ∩ Y) :=
    d.mono Set.inter_subset_left Set.inter_subset_left
  have r : Local (proj (L ∩ Y) : Endo) L := (proj_local _).more Set.inter_subset_left
  have t : Local (proj (J ∩ Y) : Endo) J := (proj_local _).more Set.inter_subset_left
  rw [Set.union_inter_distrib_right,proj_both k,shift_chain g g',shift_add,shift_add,
    u.apart d.symm t,v.apart d (r.conj u.slice)]

theorem Degree.adjust (h : Degree s s M d N) (u : Local M L) (eq : ∀ i ∈ L, s i = t i) :
    Degree t t M d N := by
  have r (i) (m : i.1 ∈ L) : phase t i = phase s i := by rw [phase,phase,eq _ m]
  constructor
  · intro i j k
    obtain ⟨a,b⟩ := u.slot k
    rw [r i a,r j b]
    exact h.bound i j k
  intro i j
  rw [h.tight]
  by_cases k : slot M i j = 0
  · simp [k]
  obtain ⟨a,b⟩ := u.slot k
  rw [r i a,r j b]

theorem tip_nil (a : I) (M : Endo) (p : P) : tip a M (tip a M p) = 0 := by
  unfold tip
  obtain ⟨q,rfl⟩ := LinearMap.injective_iff_surjective.mp (adj_inj (flipped a)) p
  rw [shift_adj,shift_adj]
  have z : lower M (lower M q) = 0 := by
    change ((0,(M (0,0)).2):P) = 0
    rw [show ((0,0):P) = 0 from rfl,map_zero];rfl
  rw [z,map_zero]

end NR15.Radius
