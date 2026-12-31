import NR53.InitLabPeriodChoice
import NR53.GatherWedge

/-! A confined operator on each child respects the signed concatenation of two disjoint selected supports. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Matrix Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t : ℕ} {L M : Set (Fin n)} {j i : Fin n}
  {S T : Set G} {s p : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) E} {Q : G → Tagged F (Fin n) E}
  {w b u d : ℤ} {atom : E → Set (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y z t₀ : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}

section
variable {Δ Δ' : Set (Fin n)}

theorem Traces.unit (g : Confined A₀ L) :
    Traces L ∅ A₀ 1 :=
  ⟨Set.empty_subset _,[],by simp,by simp,fun _ => (mul_one _).trans (one_mul _).symm,
    g.one.symm⟩

theorem Traces.extend (q : Traces L Δ A₀ x) (B : Op) :
    Traces L Δ (A₀.trans B) (B x) := by
  obtain ⟨d,Z,n,l,c,rfl⟩ := q
  exact ⟨d,Z,n,l,c,rfl⟩

theorem Traces.merge (q : Traces L Δ A₀ x) (r : Traces M Δ' A₁ y)
    (g : Confined A₀ L) (u : Confined A₁ M) (a : Disjoint L M) :
    Traces (L ∪ M) (Δ ∪ Δ') (A₀.trans A₁) (x*y) := by
  obtain ⟨d,X,h,l,c,rfl⟩ := q
  obtain ⟨e,Y,k,b,f,rfl⟩ := r
  have s (i) (v : i ∈ X) := d ((l i).mp v)
  have t (i) (v : i ∈ Y) := e ((b i).mp v)
  refine ⟨Set.union_subset_union d e,X++Y,List.nodup_append.mpr
    ⟨h,k,fun i v j z p => Set.disjoint_left.mp a (s _ v) (p.symm ▸ t _ z)⟩,
    fun i => List.mem_append.trans (or_congr (l i) (b i)),?_,?_⟩
  · intro z
    rw [List.reverse_append,show term F (_++_) = _ from word_append _ _ _,
      ← mul_assoc,f,mul_assoc,c,mul_assoc]
  have h₀ : OnAxes L (term F X.reverse) :=
    term_in (fun i v => s i (List.mem_reverse.mp v))
  have v : OnAxes Lᶜ (term F Y.reverse) :=
    term_in (fun i w => Set.disjoint_left.mp a.symm (t i (List.mem_reverse.mp w)))
  have m := (g.inside (Set.Subset.refl _) h₀).more
    (show L ⊆ Mᶜ from fun _ e => Set.disjoint_left.mp a e)
  rw [LinearEquiv.trans_apply,List.reverse_append,
    show term F (Y.reverse++X.reverse) = _ from word_append _ _ _,
    g.remote.product v,← f,u.remote.product m]

end

/-! Tag-carrying joins allow relabeling and splitting while preserving all physical pairs and the entire raw exterior value. -/
namespace BundleTags

section
variable {G' : Type} {Q' : G' → Tagged F (Fin n) E} {T' : Set G'}

theorem rename (h : Use Q S J w b x y) {f : G → G'}
    (m : ∀ i ∈ S, f i ∈ T') (inj : Set.InjOn f S)
    (same : ∀ i ∈ S, Q i = Q' (f i)) :
    Use Q' T' J w b x y := by
  induction h generalizing T' with
  | empty => exact .empty _
  | @take S i _ _ _ _ _ _ _ _ _ _ h g _ ih =>
    rw [same _ h] at g
    refine .take (m i h) g (ih ?_ (inj.mono Set.sdiff_subset) (fun j e => same _ e.1))
    intro j v
    exact ⟨m _ v.1,fun e => v.2 (inj v.1 h e)⟩

theorem widen (h : Use Q S J w b x y) (e : S ⊆ T) : Use Q T J w b x y :=
  rename h (f:=id) (fun _i g => e g) (Set.injOn_id _) (fun _ _ => rfl)

def Commutes (Q : G → Tagged F (Fin n) E) (S : Set G) :=
  ∀ i ∈ S, ∀ ⦃J w b x y⦄, Q i J w b x y → ∀ z, z*x = x*z

theorem split (h : Use Q S J w b x y) (T : Set G) (r : Commutes Q S) :
    ∃ J₁ w₁ b₁ x₁ y₁ J₂ w₂ b₂ x₂ y₂, Use Q (S ∩ T) J₁ w₁ b₁ x₁ y₁ ∧
      Use Q (S \ T) J₂ w₂ b₂ x₂ y₂ ∧ J = J₁ ∪ J₂ ∧ x = x₁*x₂ := by
  induction h with
  | empty => exact ⟨_,_,_,_,_,_,_,_,_,_,.empty _,.empty _,by simp,by simp⟩
  | @take S i w b u d x y z t J K m q _ ih =>
    obtain ⟨J₁,l,a,c,e,J₂,k,f,g,j,v,h,rfl,rfl⟩ := ih (fun i r₀ => r i r₀.1)
    by_cases z : i ∈ T
    · exact ⟨_,_,_,_,_,_,_,_,_,_,.take ⟨m,z⟩ q (widen v (by grind)),widen h (by grind),
        (Finset.union_assoc _ _ _).symm,(mul_assoc _ _ _).symm⟩
    · refine ⟨_,_,_,_,_,_,_,_,_,_,widen v (by grind),.take ⟨m,z⟩ q (widen h (by grind)),
        by rw [Finset.union_left_comm],?_⟩
      rw [← mul_assoc,← mul_assoc,r i m q c]

end

/-! An empty collection contributes the scalar unit. A singleton contributes either its own chosen support or the same empty response. -/
theorem none (r : Use Q S J w b x y) (e : ∀ i, i ∉ S) :
    J = ∅ ∧ x = 1 := by
  cases r with
  | empty => exact ⟨rfl,rfl⟩
  | take h => exact (e _ h).elim

theorem single {k : G} (r : Use Q {k} J w b x y) (f : Q k ∅ 0 0 1 1) :
    ∃ w b y, Q k J w b x y := by
  cases r with
  | empty => exact ⟨_,_,_,f⟩
  | @take _ i _ _ _ _ _ _ _ _ _ _ h a t =>
    rw [Set.mem_singleton_iff] at h
    subst i
    have u := none t (by simp)
    rw [u.1,u.2,mul_one,union_empty]
    exact ⟨_,_,_,a⟩

theorem both {U₀ : Set G} (h : Use Q S J w b x y) (r : Commutes Q S)
    (a : S ∩ T = T) (v : S \ T = U₀) :
    ∃ J₁ w₁ b₁ x₁ y₁ J₂ w₂ b₂ x₂ y₂, Use Q T J₁ w₁ b₁ x₁ y₁ ∧
      Use Q U₀ J₂ w₂ b₂ x₂ y₂ ∧ J = J₁ ∪ J₂ ∧ x = x₁*x₂ := by
  have u := split h T r
  rwa [a,v] at u

theorem Commutes.shelves {piles : Fin n → Pile F} {pin : G → Fin n}
    {zone : G → Set (Fin n)}
    (h : ∀ i ∈ S, Shelf s p piles (pin i) (zone i) (Recover.forget (Q i)))
    (o : ∀ i, s i % 2 = 1) : Commutes Q S := by
  intro i m J w b x y e
  obtain ⟨r,a⟩ := ((h i m).real o).bound ⟨J,e⟩
  exact r.central o a

end BundleTags

/-! Joining child explanations traces every selected key even if the order of choices differs from the physical postorder. -/
namespace Explains

theorem empty (g : Confined A₀ L) :
    Explains atom L A₀ (Use Q ∅) := by
  intro J w b x y t
  obtain ⟨rfl,rfl⟩ := BundleTags.none t (by simp)
  rw [chosen_nil]
  exact Traces.unit g

theorem singleton {k : G} (q : Explains atom L A₀ (Q k)) (h : Q k ∅ 0 0 1 1) :
    Explains atom L A₀ (Use Q {k}) := by
  intro J w b x y t
  obtain ⟨_,_,_,e⟩ := BundleTags.single t h
  exact q e

theorem fork (g : Confined A₀ L) (f : Confined A₁ M) (d : Disjoint L M)
    (q : Explains atom L A₀ (Use Q S)) (r : Explains atom M A₁ (Use Q T))
    (u : S ∩ T = ∅) (c : BundleTags.Commutes Q (S ∪ T)) :
    Explains atom (L ∪ M) (A₀.trans A₁) (Use Q (S ∪ T)) := by
  intro J w b x y t
  have h : Disjoint S T := Set.disjoint_iff_inter_eq_empty.mpr u
  have e : (S ∪ T) ∩ S = S := Set.inter_eq_self_of_subset_right Set.subset_union_left
  have v : (S ∪ T) \ S = T := by
    ext i
    exact ⟨fun g => g.1.resolve_left g.2,fun r => ⟨Or.inr r,Set.disjoint_left.mp h.symm r⟩⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,a,h,rfl,rfl⟩ := BundleTags.both t c e v
  rw [chosen_union]
  exact (q a).merge (r h) g f d

end Explains

end NR53.Branched.Rescan.Period
