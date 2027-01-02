import NR15.Root.MdHistory

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger
open scoped symmDiff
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

structure Scene (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (a : Layout p S n) (c : Upper (Fin n)) (ρ : Fin n → Fin n)
    (π τ χ : Fin n → ℤ) (Q : FamilyOut F (Fin n)) (A₀ : Op) (M : Form F (Fin n → F))
    (E : Op) (η : Fin n → ℤ) : Prop where
  space : Space a c
  build : Upper.Build true c ρ π τ χ Q A₀
  odd : ∀ i, χ i % 2 = 1
  uniform : c.uniform χ
  legal : Legal τ χ M
  outside : ∀ i ∉ c.zone, τ i = π i
  prices : Rates a J w L η
  real : Branched.Represents A J S a (reads (forestForm M A₀) E)

theorem Scene.apply (s : Scene A w L J a c ρ π τ χ Q A₀ M E η)
    (v : History (mates a) k c ρ π χ E η δ)
    (q : Signal c ρ φ π χ (scalarRow (forestForm M A₀)) (scalarRow (forestForm N A₁)) Y W H)
    (sub : S' ⊆ S) (units : ∀ i, i ∈ W ↔ i ∈ a.cuts S') (inner : ∀ i ∈ Y, i ∈ c.zone)
    (b : Upper.Display true c φ (twist (Y++W) π) p₂ (twist (Y++W) χ) Q' A₁ N)
    (u : c.uniform (twist (Y++W) χ))
    (out : ∀ i ∉ c.zone, p₂ i = twist (Y++W) π i) :
    ∃ E' η' δ',
      History (mates a) k c φ (twist (Y++W) π) (twist (Y++W) χ) E' η' δ' ∧
      Scene A w L (J ∆ project a c Y) (a.restrict sub) c φ
        (twist (Y++W) π) p₂ (twist (Y++W) χ) Q' A₁ N E' η' ∧
      account w L (J ∆ project a c Y) S' δ' = account w L J S δ + weight π (Y++W) := by
  obtain ⟨E',δ',v',t,m⟩ := v.advance q s.real sub
    (s.space.projected q.separate q.changes inner units)
  refine ⟨_,_,_,v',⟨s.space.restrict sub,b.clean.build,odd_twist _ s.odd,u,
    b.legal,out,s.prices.pivot _ sub,t⟩,?_⟩
  exact balance s.prices sub m

theorem Scene.released {b z : ℤ} {Ω : Set (Fin n)} {G : Op}
    (s : Scene A w L J a c ρ π τ χ Q A₀ M (E.trans G) η)
    (old : History (mates a) k d θ π₁ χ₂ E η δ)
    (sp : Space a d) (eq : d.zone = c.zone)
    (o : ∀ i, χ₂ i % 2 = 1) (orient : d.uniform χ₂)
    (base : ∀ i ∉ d.zone, π₁ i = π i)
    (r : Restored d θ φ Ω π₁ χ₂ τ z b M (G.trans A₀) Y p₂ K)
    (a' : Upper.Display true d φ (twist Y π₁) p₂ (twist Y χ₂) Q' A₁ N)
    (u : Upper.Residue d (twist Y π₁) (twist Y χ₂) H) (q : K = H.plus (forestForm N A₁)) :
    ∃ E' η' δ',
      History (mates a) k d φ (twist Y π₁) (twist Y χ₂) E' η' δ' ∧
      Scene A w L (J ∆ project a d Y) a d φ (twist Y π₁) p₂ (twist Y χ₂) Q' A₁ N E' η' ∧
      account w L (J ∆ project a d Y) S δ' = account w L J S (δ+z) := by
  have sig := signal_of_test s.build.operator s.build.confined.one r a' u q
  have vis := sp.projected sig.separate sig.changes r.inside (S':=S) (W:=[])
    (fun i => by simp [a.single])
  obtain ⟨E',δ',v',t,m⟩ := old.advance sig s.real (Finset.Subset.refl _) vis
  rw [List.append_nil] at v'
  refine ⟨_,_,_,v',⟨sp,a'.clean.build,odd_twist _ o,orient.turn r.pairs,
    a'.legal,?_,s.prices.pivot _ (Finset.Subset.refl _),t⟩,?_⟩
  · intro i y
    rw [r.fixed i y, twist,ite_eq_right (mt (r.inside i) y),base i y,
      s.outside i (by rwa [← eq])]
  · have b' := balance s.prices (Finset.Subset.refl _) m
    rw [List.append_nil,r.price] at b'
    rw [b']
    unfold account
    omega

variable {x : Ext F (Fin n → F)}
theorem Scene.unload
    (s : Scene A w L J a c ρ π τ χ Q A₀ M (E.trans (Ledger.chain B U D l₀))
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
      Scene A w L (J ∆ project a d Y) a d φ (twist Y (blend (.refl _) c π₀ π)) p₂
        (twist Y (blend (.refl _) c B.side χ)) Q₂ C N E' η' ∧
      account w L (J ∆ project a d Y) S δ' = account w L J S (δ + ∑ g, Ledger.amounts B D g) ∧
      ∀ T, Possible Q τ M (a.removed T) ↔ Possible Q₂ p₂ N (a.removed T) := by
  have o := blend_odd data.odd s.odd (.refl _) c
  have u := a'.oriented s.build.separate s.uniform data.hue (v.hinged s.build data.odd s.odd π₀)
  have out (i : Fin n) (m : i ∉ d.zone) : i ∉ c.hidden :=
    fun t => m (a'.zone ▸ c.hidden_subset t)
  have sp := a'.extend s.space pairs
  obtain ⟨Q₂,C,N,H,b,k',q,e⟩ := z.equal_test r o (fun i m => blend_ordinary (out i m)) u s.legal
  obtain ⟨E',η',δ',x',y',a₀⟩ := s.released (past.expose src a') sp a'.zone.symm o u
    (fun i m => blend_ordinary (out i m)) r b k' q
  exact ⟨E',η',δ',Q₂,C,N,x',y',a₀,fun T => e _ (fun i m => sp.out T i (mem_toList.mpr m))⟩

def VisibleEq (a : Layout p S n) (c : Upper (Fin n)) (J K : Selection p) :=
  ∀ j, a.leg (j,false) ∉ c.hidden → (j ∈ J ↔ j ∈ K)

theorem VisibleEq.join {J' : Selection p} (a' : Fills Γ c d univ) (t : ∀ i ∈ Y, i ∈ c.hidden)
    (q : VisibleEq a d (J ∆ project a d Y) J') : VisibleEq a c J J' := by
  intro j m
  have f : j ∉ project a d Y := fun x => m (t _ (in_project.mp x).1)
  rw [← q j (fun y => m (a'.enclosed y)),mem_symmDiff]
  simp [f]

def Result (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (a : Layout p S n) (c : Upper (Fin n)) (Q : FamilyOut F (Fin n)) (τ : Fin n → ℤ)
    (M : Form F (Fin n → F)) (δ : ℤ) :=
  ∃ K, Completed A K S ∧ account w L K S 0 = account w L J S δ ∧ VisibleEq a c J K ∧
    ∀ T, T ⊆ S → (Possible Q τ M (a.removed T) ↔ ∃ K', Tight A w L K S K' T)

theorem History.correct (b : History (mates a) k c ρ π χ E η δ)
    (s : Scene A w L J a c ρ π τ χ Q A₀ M E η) :
    Result A w L J a c Q τ M δ := by
  induction k generalizing J c ρ π τ χ Q A₀ M E η δ with
  | zero =>
    cases b with
    | base e =>
      obtain ⟨w,y⟩ := ground s.space e s.build s.legal s.prices s.outside s.real
      exact ⟨J,w,rfl,fun _ _ => Iff.rfl,y⟩
  | succ k ih =>
    cases b with
    | @atop V _ _ _ _ _ _ _ _ _ π₀ _ _ _ B Γ U D O l₀ data pairs path h order all src past =>
      obtain ⟨d,m,j⟩ := (data.storage path).surface h s.build s.odd order all
      have u := m.oriented s.build.separate s.uniform data.hue (h.hinged s.build data.odd s.odd π₀)
      have o := blend_odd data.odd s.odd (.refl _) c
      have outside (i : Fin n) (n : i ∉ d.zone) : i ∉ c.hidden :=
        fun t => n (m.zone ▸ c.hidden_subset t)
      obtain ⟨_,_,Y,_,_,_,_,_,_,_,_,z,r⟩ :=
        j.semantics.complete o (fun i y => blend_ordinary (outside i y)) u s.legal
      obtain ⟨_,_,_,_,_,_,v',s',eq,e⟩ := s.unload data pairs h src past m z r
      obtain ⟨K,t,w,i,u⟩ := ih v' s'
      exact ⟨K,t,w.trans eq,i.join m r.hidden,fun T p => (e T).trans (u T p)⟩

end NR53.Wedge.Spin.Deferred.Nested

