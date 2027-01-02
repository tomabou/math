import NR15.Flag.BriefPrice

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff Classical
namespace Brief
variable {V F : Type} [Field F] [DecidableEq F] [Fintype V] [DecidableEq V] {n : ℕ}
variable {r₀ : Bool} {g : V}
  {B : Base V n} {D D' : V → Act F n} {θ ρ φ : Fin n → Fin n} {π₀ π χ τ π₁ χ₂ p₂ s₂ : Fin n → ℤ}
  {l : ℤ} {j₀ i₀ : Fin n} {H M N K : Form F (Fin n → F)}
  {Γ : V → Upper (Fin n)} {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)} {P : V → Tagged F (Fin n) (Fin n)}
  {l₀ l₁ : List V} {S₀ S₁ : Finset V}
  {c d a₁ a₂ : Upper (Fin n)} {β : Spin.Structure (Fin n)}
  {Q Q' : FamilyOut F (Fin n)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {R T : Ext F (Fin n → F) →ₗ[F] F}
  {X Y W : List (Fin n)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
local notation "Test" => Ext F (Fin n → F) →ₗ[F] F

variable {O : V → FamilyOut F (Fin n)} {k : ℕ} {δ : ℤ} {η : Fin n → ℤ}
  {f : Fin n → Fin n → Prop} {E : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r p h : ℕ} {J V₀ : Selection p} {S S' : Selection r} {a : Layout p S n} 
  {A : Mat F r p} {w : Fin p → ℤ} {L : Prices r h}

structure Corner (A : Mat F r p) (w : Fin p → ℤ) (J : Selection p)
    (a : Layout p S n) (c : Upper (Fin n)) (ρ : Fin n → Fin n)
    (π τ χ : Fin n → ℤ) (Q : FamilyOut F (Fin n)) (A₀ : Op) (M : Form F (Fin n → F))
    (E : Op) (η : Fin n → ℤ) : Prop where
  space : Space a c
  build : ∃ u, Upper.Build u c ρ π τ χ Q A₀
  odd : ∀ i, χ i % 2 = 1
  uniform : c.uniform χ
  legal : Legal τ χ M
  outside : ∀ i ∉ c.zone, τ i = π i
  prices : PairRates a J w η
  real : Branched.Represents A J S a (reads (forestForm M A₀) E)

theorem Corner.released {b z : ℤ} {Ω : Set (Fin n)} {G : Op}
    (s : Corner A w J a c ρ π τ χ Q A₀ M (E.trans G) η)
    (old : History (mates a) k d θ π₁ χ₂ E η δ)
    (sp : Space a d) (eq : d.zone = c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (orient : d.uniform χ₂)
    (base : ∀ i ∉ d.zone, π₁ i = π i)
    (r : Restored d θ φ Ω π₁ χ₂ τ z b M (G.trans A₀) Y p₂ K)
    (a' : Upper.Display true d φ (twist Y π₁) p₂ (twist Y χ₂) Q' A₁ N)
    (u : Upper.Residue d (twist Y π₁) (twist Y χ₂) H) (q : K = H.plus (forestForm N A₁)) :
    ∃ E' η' δ',
      History (mates a) k d φ (twist Y π₁) (twist Y χ₂) E' η' δ' ∧
      Corner A w (J ∆ project a d Y) a d φ (twist Y π₁) p₂ (twist Y χ₂) Q' A₁ N E' η' ∧
      total w (J ∆ project a d Y) δ' = total w J (δ+z) := by
  have sig := signal_of_test s.build.choose_spec.operator s.build.choose_spec.confined.one r a' u q
  have vis := sp.projected sig.separate sig.changes r.inside (S':=S) (W:=[])
    (fun i => by simp [a.single])
  obtain ⟨E',δ',v',t,m⟩ := old.advance sig s.real (Finset.Subset.refl _) vis
  rw [List.append_nil] at v'
  refine ⟨_,_,_,v',⟨sp,⟨true,a'.clean.build⟩,odd_twist _ o,orient.turn r.pairs,
    a'.legal,?_,s.prices.pivot _,t⟩,?_⟩
  · intro i y
    rw [r.fixed i y, twist,ite_eq_right (mt (r.inside i) y),base i y,
      s.outside i (by rwa [← eq])]
  · rw [List.append_nil] at m
    have b' := s.prices.balance m
    rw [r.price] at b'
    rw [b']
    unfold total
    omega

variable {x : Ext F (Fin n → F)}
theorem Corner.unload
    (s : Corner A w J a c ρ π τ χ Q A₀ M (E.trans (Ledger.chain B U D l₀))
      (blend (.refl _) c η π))
    (data : Saved B θ π₀ Γ U O) (pairs : ∀ g, (Γ g).full.Pairs (mates a))
    (v : Synced (.refl _) B D c ρ π χ) (src : Covers Γ a₁)
    (past : History (mates a) k a₁ θ π₀ B.side E η δ)
    (a' : Fills Γ c d univ)
    (z : Replacement d θ φ c.hidden (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ)
      τ χ (∑ g, Ledger.amounts B D g) (∑ g, Ledger.weights B D g) Q
      ((Ledger.chain B U D l₀).trans A₀) x Y p₂ s₂ Q' A₁ G₀ G₁ X)
    (r : Restored d θ φ c.hidden (blend (.refl _) c π₀ π) (blend (.refl _) c B.side χ)
      τ (∑ g, Ledger.amounts B D g) (∑ g, Ledger.weights B D g) M
      ((Ledger.chain B U D l₀).trans A₀) Y p₂ K) :
    ∃ E' η' δ' Q₂ C N,
      History (mates a) k d φ (twist Y (blend (.refl _) c π₀ π))
        (twist Y (blend (.refl _) c B.side χ)) E' η' δ' ∧
      Corner A w (J ∆ project a d Y) a d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C N E' η' ∧
      total w (J ∆ project a d Y) δ' = total w J (δ + ∑ g, Ledger.amounts B D g) ∧
      ∀ T, (Possible Q τ M (a.removed T) ↔ Possible Q₂ p₂ N (a.removed T)) ∧
        ∑ i ∈ a.removed T, τ i = ∑ i ∈ a.removed T, p₂ i := by
  have o := blend_odd data.odd s.odd (.refl _) c
  have u := a'.oriented s.build.choose_spec.separate s.uniform data.hue (v.hinged s.build.choose_spec data.odd s.odd π₀)
  have out (i : Fin n) (m : i ∉ d.zone) : i ∉ c.hidden :=
    fun t => m (a'.zone ▸ c.hidden_subset t)
  have sp := a'.extend s.space pairs
  obtain ⟨Q₂,C,N,H,b,k',q,e⟩ := z.equal_test r o (fun i m => blend_ordinary (out i m)) u s.legal
  obtain ⟨E',η',δ',x',y',a₀⟩ := s.released (past.expose src a') sp a'.zone.symm o u
    (fun i m => blend_ordinary (out i m)) r b k' q
  refine ⟨E',η',δ',Q₂,C,N,x',y',a₀,fun T => ⟨e _ (fun i m => sp.out T i (mem_toList.mpr m)),?_⟩⟩
  apply sum_congr rfl
  exact fun i h => (r.fixed i (sp.out T i (mem_toList.mpr h))).symm


theorem recover (b : History (mates a) k c ρ π χ E η δ)
    (s : Corner A w J a c ρ π τ χ Q A₀ M E η) (T : Selection r) (sub : T ⊆ S) :
    Possible Q τ M (a.removed T) ↔
      realized A w T (total w J δ - ∑ i ∈ a.removed T, τ i) := by
  induction k generalizing J c ρ π τ χ Q A₀ M E η δ with
  | zero =>
    cases b with
    | base e => exact ground s.space e s.build.choose_spec s.legal s.prices s.real sub
  | succ k ih =>
    cases b with
    | @atop V _ _ _ _ _ _ _ _ _ π₀ _ _ _ B Γ U D O l₀ data pairs path h order all src past =>
      obtain ⟨d,m,j⟩ := (data.storage path).surface h s.build.choose_spec s.odd order all
      have u := m.oriented s.build.choose_spec.separate s.uniform data.hue (h.hinged s.build.choose_spec data.odd s.odd π₀)
      have o := blend_odd data.odd s.odd (.refl _) c
      have outside (i : Fin n) (n : i ∉ d.zone) : i ∉ c.hidden :=
        fun t => n (m.zone ▸ c.hidden_subset t)
      obtain ⟨_,_,Y,_,_,_,_,_,_,_,_,z,r⟩ :=
        j.semantics.complete o (fun i y => blend_ordinary (outside i y)) u s.legal
      obtain ⟨_,_,_,_,_,_,v',s',eq,e⟩ := s.unload data pairs h src past m z r
      rw [(e T).1,ih v' s',eq,(e T).2]

end Brief
end NR53.Wedge.Spin.Deferred.Nested
