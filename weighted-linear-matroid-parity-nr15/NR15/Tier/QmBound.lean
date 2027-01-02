import NR15.Tier.QlShift
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Track
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Skew
open Finset Module Matrix NR15.Height
open scoped Classical
variable {F I : Type} [Field F]
variable [DecidableEq I] [Fintype I]
  {x y z : Wedge.Ext F (I → F)} {a b l w o d e β : ℤ}
  {p q s π : I → ℤ} {θ η : Option ℤ}
  {X Y : List I} {i j k : I} {L J Δ : Set I} {A : Form F (I → F)} {v : I → F}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {P Q R S : FamilyOut F I}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {r : Bool}
variable {κ₁ : Archive F I} {ρ : I → I} {α : Upper I} {π₀ : I → ℤ}


theorem Ended.upper (h : Ended κ₁ c m (t+1) θ) (e : m ≤ t)
    (k : κ.Known t L π p s l j v B) (g : Regraded κ κ₁ β π₀ Δ)
    (u : X.Nodup) (d : Exactly Δ L X) (a : weight π₀ X = w) :
    tally κ₁ c t ≤ earn (c t) θ (p j - β*w) l := by
  have f : Exactly Δ {i | κ.zone t i} X := fun i =>
    (d i).trans (and_congr_left' (k.area i).symm)
  have b := g.starts t k.valid X u f
  rw [show beginAt κ t = p j from k.base,a] at b
  have r : lengthAt κ₁ t = l := (g.lengths t k.valid).trans k.time
  have y : linked κ₁ c t → c t = none ∨ lower (c t) l = θ := by
    rintro (v|⟨j,q,v⟩)
    · exact .inl v
    right
    rw [←r]
    obtain ⟨a,u,ge⟩ := q
    exact h t (mem_Ico.mpr ⟨e,Nat.lt_succ_self _⟩) j ge.1 ⟨a,u,ge⟩ v
  rw [tally,b,r,earn,Height.gap]
  by_cases q : linked κ₁ c t
  · rw [ite_eq_left q,ite_eq_left (y q)]
  rw [ite_eq_right q]
  split <;> omega

theorem off (g : Regraded κ κ₁ β π₀ Δ) (k : κ.Known t L π p s l j v B)
    (u : Touches κ₁ c Δ) (a : (marks L Δ).card = 0) :
    tally κ₁ c t = 0 := by
  have z : c t = none := by
    by_contra q
    obtain ⟨i,v,b⟩ := u t (k.valid.trans_eq g.count.symm) q
    have e := (k.area i).mp ((g.zones t k.valid _).mp b)
    have h : i ∈ marks L Δ := mem_filter.mpr ⟨mem_univ _,e,v⟩
    rw [card_eq_zero.mp a] at h
    exact notMem_empty _ h
  rw [tally,ite_eq_left (show linked κ₁ c t from .inl z),z]
  rfl

theorem marked (q : Exactly Δ L X) (v : X.Nodup) :
    (marks L Δ).card = X.length := by
  have b : marks L Δ = X.toFinset := by
    ext i
    simp [marks,q i]
  rw [b,List.toFinset_card_of_nodup v]

theorem marks_merge (d : Disjoint L J) (Δ : Set I) :
    (marks (L ∪ J) Δ).card = (marks L Δ).card + (marks J Δ).card := by
  have b : marks (L ∪ J) Δ = marks L Δ ∪ marks J Δ := by
    ext i
    simp [marks,or_and_right]
  rw [b,card_union_of_disjoint]
  intro s v w i h
  exact (Set.disjoint_left.mp d (mem_filter.mp (v h)).2.1 (mem_filter.mp (w h)).2.1).elim

def Rated (κ : Archive F I) (π₀ : I → ℤ) (m t : ℕ) (L : Set I) (p : I → ℤ)
    (B : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)) (P : FamilyOut F I) : Prop :=
  ∀ ⦃κ₁ β Δ c θ⦄, Regraded κ κ₁ β π₀ Δ → Touches κ₁ c Δ → Ended κ₁ c m t θ →
    ∀ ⦃w b x y⦄, P w b x y → Chose Δ L B x →
      Record β θ p w (marks L Δ).card (Cost κ₁ c m t) y

theorem Rated.retune (z : Rated κ π₀ m t L p B P)
    (h : ∀ ⦃w b x y⦄, P w b x y → OnAxes L y) (e : ∀ i ∈ L, p i = q i) :
    Rated κ π₀ m t L q B P := by
  intro τ β Δ c θ g u a w b x y v d
  have r := z g u a v d
  exact ⟨r.part.region (erase_place (h v)) e,r.all.region (h v) e,r.empty⟩

theorem Rated.fork (d : Disjoint L J)
    (a : κ.Span m n L) (b : κ.Span n t J) (r : m ≤ n) (s : n ≤ t) (f : t ≤ κ.count)
    (split : ∀ ⦃Δ w b x y w' b' x' y'⦄, P w b x y → Q w' b' x' y' →
      Chose Δ (L ∪ J) (B.trans E) (x*x') → Chose Δ L B x ∧ Chose Δ J E x')
    (u : Rated κ π₀ m n L p B P) (v : Rated κ π₀ n t J p E Q) :
    Rated κ π₀ m t (L ∪ J) p (B.trans E) (combine P Q) := by
  intro τ β Δ c θ g z h w b x y e d₀
  obtain ⟨w,b,x,y,w',b',x',y',u₀,v₀,rfl,rfl,rfl,rfl⟩ := e
  obtain ⟨e₀,e₁⟩ := split u₀ v₀ d₀
  obtain ⟨g₀,g₁⟩ := h.fork g a ‹κ.Span n t J› d r s f
  rw [marks_merge d,Cost,←sum_Ico_consecutive _ r s]
  exact (u g z g₀ u₀ e₀).fork (v g z g₁ v₀ e₁)

end NR15.Tier.Track
