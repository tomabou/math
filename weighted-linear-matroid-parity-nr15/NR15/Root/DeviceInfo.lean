import NR15.Root.Device

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Index
open NR53 NR15.DP NR15.Run Finset Flag.Symbol

variable {F : Type} [Field F] [DecidableEq F] {M N X Y D S T V : Finset ℕ}
  {i j k l n p q h : ℕ} {u v w : ℕ → ℕ} {a b d : Clan}

variable {g : Door} {W : Window}

variable {A B : Sites} {book : Book} {c : ℕ} {x : Page}

variable {s : Sector F}

variable {α β γ : World} {Z Z' : Finset ℕ} {r : Bag} {o : Info} {f : Vault}

variable {σ : Schema} {y y₁ y₂ : Device F} {a₀ b₀ : Col F} {ρ : F} {δ : Bool}

theorem Layout.void (t : Layout X D h α σ) (m : i ∈ origin X D δ) : i ≠ 0 :=
  fun e => t.no _ (e ▸ m)

theorem Layout.valid (t : Layout X D h α σ) (q : Private X D α σ y) :
    Valid (range α.size) (sectors σ y) := by
  unfold sectors
  split
  next m => exact mono_valid (mem_range.mpr (q m).1)
  intro j m _
  change j < Index.count σ at m
  change Index.named σ j ∈ range α.size
  rw [t.named j m]; exact mem_range.mpr (m.trans_le t.count)

theorem sectors_count (y : Device F) (σ : Schema) : (sectors σ y).1 ≤ Index.count σ + 1 := by
  unfold sectors
  split <;> simp [mono]

theorem Layout.support (t : Layout X D h α σ) (q : Private X D α σ y) (b : Bool)
    (m : i < width σ) :
    i ∈ coverage (sites α b) (sectors σ y) (sectors σ y).1 ↔
      i ∈ origin X D b ∧ core σ y i ≠ 0 := by
  unfold sectors core
  split
  next e =>
    change i ∈ coverage (sites α b) (mono F (site y)) 1 ↔ _
    rw [mono_cover]
    exact (q e).2 _ _ m
  rw [coverage_mem]
  change (∃ j < Index.count σ, table y j ≠ 0 ∧ i ∈ sites α b (Index.named σ j)) ↔ _
  constructor
  · rintro ⟨j,l,a,k⟩
    rw [t.named _ l,t.grouped _ l _ _ m] at k
    exact ⟨k.1,by rwa [k.2,ite_eq_left l]⟩
  rintro ⟨l,n⟩
  split at n
  next e =>
    refine ⟨_,e,n,?_⟩
    rw [t.named _ e,t.grouped _ e _ _ m]
    exact ⟨l,rfl⟩
  contradiction

theorem Image.members (q : Image X D α σ a₀ y) (t : Layout X D h α σ)
    (m : i ∈ origin X D δ) (l : a₀ i ≠ 0) : i < Index.cut y := by
  by_contra e
  exact l (by rw [← q.applies _ _ m,get,ite_eq_right (t.void m),ite_eq_right e])

theorem Layout.detail (t : Layout X D h α σ)
    (q : Private X D α σ y) (r : Index.cut y ≤ width σ)
    (d : Bool) (i : ℕ) :
    i ∈ origin X D d ∧ get σ y i ≠ 0 ↔
      i ∈ coverage (sites α d) (sectors σ y) (sectors σ y).1 ∧ i < Index.cut y := by
  constructor
  · rintro ⟨m,l⟩
    rw [get,ite_eq_right (t.void m)] at l
    split at l
    next a => exact ⟨(t.support q _ (a.trans_le r)).mpr ⟨m,l⟩,a⟩
    contradiction
  rintro ⟨m,l⟩
  obtain ⟨a,e⟩ := (t.support q _ (l.trans_le r)).mp m
  exact ⟨a,by rwa [get,ite_eq_right (t.void a),ite_eq_left l]⟩

end NR15.Root.Index
