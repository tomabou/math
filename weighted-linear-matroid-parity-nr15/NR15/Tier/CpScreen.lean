import NR15.Tier.CoRating
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Strip
open NR53 Matrix Finset Skew Skew.Fan Rack Ordinary NR53.Force NR53.Force.Panel NR53.Force.Heavy
open scoped Classical
variable {F : Type} [Field F]
  {I : Type} {x : Heavy F} {y : Ids × Ids}
  {B : Matrix (Bool ⊕ I) (Bool ⊕ I) F}
  {D : Fan I (Fin x.count) (Fin x.h)} {f : Fin x.p × Bool → I}
  {row : Bool ⊕ I → Bool} {num : Bool ⊕ I → ℕ} {k i n : ℕ}
  {J : Type*} {T : J → ℝ}

variable [DecidableEq F]
section
variable [Fintype I] [DecidableEq I]
theorem cheapest (g : Fringe x D f row num B) (a : Alt B) (c : Common x D)
   {L : Set (Fin x.p)} {C : Set (Fin x.count)} (w : Valid B D f L C) :
   (fast x).1 = true ∧ rank x (fast x) ≤ C.ncard + L.ncard := by
  have y : Wins (outcome x) (C.ncard+L.ncard) := by
    unfold outcome
    apply winner
    rcases locate g c w.1 with b|⟨k,z,r⟩
    · exact .inl (optimal g a (colRange x) b w)
    exact .inr ⟨k,z,optimal g a (rowRange x k) r w⟩
  refine ⟨y.1,?_⟩
  obtain ⟨d,r,e⟩ := from_slot x
  rw [fast,e]
  rw [e,Wins,accurate r] at y
  exact y.2

theorem correct (g : Fringe x D f row num B) (a : Alt B) (v : (fast x).1 = true) :
    Valid B D f (mask x.p (fast x).2.1) (mask x.count (fast x).2.2) := by
  obtain ⟨d,r,e⟩ := from_slot x
  rw [fast,e] at v ⊢
  exact (g.query_ok a r).2 v

end

section
open Front Hubs
variable {U G : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D G}
  {z : Fin n → F} {T : Finset U}
  {d₀ : Fan (Fin n) (Fin x.count) (Fin x.h)} {f₀ : Fin x.p × Bool → Fin n}
  {ι₀ : Fin x.p ⊕ Fin x.h → Fin n} {V : Set G}
  {row : Bool ⊕ Fin n → Bool} {num : Bool ⊕ Fin n → ℕ}
  {Z : Matrix (Bool ⊕ Fin n) (Bool ⊕ Fin n) F}

theorem indispensable (l : Fringe x d₀ f₀ row num Z) (c : Common x d₀) (b : Alt Z)
    (a : Scope.agrees R V Z (build D.B D.c z)) (h : Scope R d₀ f₀ ι₀ V)
    (t : Wedge.confined R V T) (u : (fast x).1 = true)
    (eq : Set.range (R.port T) = support d₀ f₀
      (mask x.p (fast x).2.1) (mask x.count (fast x).2.2)) :
    Indispensable R z T := by
  intro S s sub
  have w : Wedge.confined R V S := by
    intro i e
    obtain ⟨j,m,r⟩ := sub ⟨i,e,rfl⟩
    exact r ▸ t j m
  have ins : ∀ i ∈ Set.range (R.port S), R.ofAxis i ∈ V := by
    rintro _ ⟨j,rfl⟩
    rw [port_tag]
    exact w _ j.1.property
  have v := ports_balanced s.inj
  have j := h.support_eq ins v
  have opt := h.options ins v
  have q := (cheapest l b c ((h.same a).mpr ⟨opt,by rw [j]; exact (success.mp s).2⟩)).2
  have k := correct l b u
  apply ticket_subset.mp
  have r := ticket_subset.mpr sub
  rw [eq,← j] at r ⊢
  exact h.retain k.1 opt q r

theorem minimal (l : Fringe x d₀ f₀ row num Z) (b : Alt Z) (c : Common x d₀)
    (a : Scope.agrees R V Z (build D.B D.c z))
    (h : Scope R d₀ f₀ ι₀ V) (r : ∃ T, Wedge.confined R V T ∧ R.success z T) :
    (fast x).1 = true ∧ ∃ T, Wedge.confined R V T ∧ R.success z T ∧ Indispensable R z T ∧
      Set.range (R.port T) = support d₀ f₀ (mask x.p (fast x).2.1) (mask x.count (fast x).2.2) := by
  obtain ⟨T,t,u⟩ := r
  obtain ⟨L,C,v⟩ := h.possible t u
  have w := (cheapest l b c ((h.same a).mpr v)).1
  obtain ⟨S,g,o,j⟩ := h.chosen ((h.same a).mp (correct l b w))
  exact ⟨w,S,g,o,indispensable l c b a h g w j,j⟩
end

end NR15.Strip

