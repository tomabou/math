import NR53.SealPrepare
import NR53.SealMark

/-! Deleting a supplied sparse list in any order preserves every retired handle and the exact rank of each survivor. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.OrderTree.Log.Renew
open Finset
variable {H n j a u k r c b : ℕ} {S U : Finset ℕ}
  {A B E K : Finset (Fin n)} {x y i : Fin n} {ρ τ : Fin n → ℕ} {σ : Fin n → Bool}
  {F : Type} [Field F] [DecidableEq F] {I : Type*} {X : Type}
variable {t t' : Book} {d₀ : Edit} {q : Anchor} {bit : Bool}
variable {μ : Fin n → ℕ} {l : Fin n} {w : ℕ}

theorem clear (d : Marked H S t σ E ρ μ A τ) (ds : List (Fin n))
    (h : ds.Nodup) (p : ds.toFinset ⊆ A) :
    let es := ds.map withdrawal
    let u := state H n t es
    Marked H S u σ E ρ μ (A \ ds.toFinset) τ ∧
      u.1.2 = t.1.2 ∧ spent H n t es = ds.length*access H := by
  induction ds generalizing A t with
  | nil => simp [d]
  | cons x ds ih =>
    obtain ⟨l,g⟩ := List.nodup_cons.mp h
    have f : x ∈ A := p (by simp)
    have y : ds.toFinset ⊆ A.erase x := by
      intro i u
      exact mem_erase.mpr ⟨fun e => l (List.mem_toFinset.mp (e ▸ u)),p (by simp [List.mem_toFinset.mp u])⟩
    have z : A \ (x::ds).toFinset = A.erase x \ ds.toFinset := by
      ext;simp;tauto
    have a := ih (d.erase f) g y
    rw [z]
    refine ⟨a.1,a.2.1,?_⟩
    change access H + spent H n (remove H t x.val) (ds.map withdrawal) = _
    rw [a.2.2,List.length_cons,add_mul,one_mul,add_comm]

/-! Insertion instructions may be ordered by axis index alone. Only previous insertions with a smaller index must lie on the left of the new cut at a common marker. -/
section

structure Aim (E : Finset (Fin n)) (ρ : Fin n → ℕ) (τ γ : Fin n → ℕ)
    (A : Finset (Fin n)) (ds : List (Fin n)) (μ : Fin n → ℕ) : Prop where
  fresh : ∀ x ∈ ds, x ∉ A
  ordered : ds.Pairwise (· < ·)
  distinct : Set.InjOn τ ((A ∪ ds.toFinset : Finset (Fin n)) : Set (Fin n))
  atPos : ∀ x ∈ ds, ∃ l ∈ E, γ x = μ l ∧
    (∀ i ∈ A, τ i < ρ l ↔ τ i < τ x) ∧
    (∀ i ∈ ds, i < x → (τ i < ρ l ↔ τ i < τ x)) ∧
    ∀ i ∈ E, ρ l ≤ ρ i ↔ τ x < ρ i

variable {γ : Fin n → ℕ} {ds : List (Fin n)}

theorem cons_set (x : Fin n) (A : Finset (Fin n)) (ds : List (Fin n)) :
    A ∪ (x::ds).toFinset = insert x A ∪ ds.toFinset := by
  ext; simp

theorem Aim.tail (h : Aim E ρ τ γ A (x::ds) μ) :
    Aim E ρ τ γ (insert x A) ds μ := by
  obtain ⟨p,q⟩ := List.pairwise_cons.mp h.ordered
  refine ⟨fun i e => fun v => (mem_insert.mp v).elim (p i e).ne' (h.fresh _ (List.mem_cons_of_mem _ e)),
    q,by rw [← cons_set]; exact h.distinct,?_⟩
  intro y e
  obtain ⟨l,m,r,s,a,b⟩ := h.atPos _ (List.mem_cons_of_mem _ e)
  refine ⟨l,m,r,?_,fun i u => a _ (List.mem_cons_of_mem _ u),b⟩
  intro i z
  rcases mem_insert.mp z with rfl|f
  · exact a _ (List.mem_cons_self) (p _ e)
  exact s _ f

theorem Aim.inserted (h : Aim E ρ τ γ A (x::ds) μ) :
    Set.InjOn τ (insert x A : Finset (Fin n)) := by
  have y := h.distinct
  rw [cons_set] at y
  exact y.mono (subset_union_left)

end

/-! Replay the ordered suffix and keep the exact change in allocated leaves, without any scan of unlisted axes. -/
section
variable {γ : Fin n → ℕ} {ds : List (Fin n)}

theorem fill (d : Marked H S t σ E ρ μ A τ)
    (h : Aim E ρ τ γ A ds μ) (v : t.1.2+ds.length ≤ limit H) :
    let es := ds.map (deposit σ γ)
    let u := state H n t es
    ∃ U, Marked H U u σ E ρ μ (A ∪ ds.toFinset) τ ∧
      u.1.2 = t.1.2+ds.length ∧
      spent H n t es + prepay H U ≤ ds.length * perInsert H + prepay H S := by
  induction ds generalizing A t S with
  | nil => exact ⟨S,by simp [d],rfl,by simp⟩
  | cons x ds ih =>
    rw [List.length_cons] at v
    obtain ⟨l,m,r,s,_,b⟩ := h.atPos x List.mem_cons_self
    let a := step H n t (deposit σ γ x)
    have f := deposit_eq H t x σ γ
    rw [r] at f
    obtain ⟨V,y,j⟩ := d.keep (h.fresh x List.mem_cons_self) m s b h.inserted (by omega)
    rw [← f.1] at y
    rw [← f.2] at j
    have g : a.1.2 = t.1.2+1 := rfl
    obtain ⟨W,k,c,p⟩ := ih y h.tail (by change a.1.2+ds.length ≤ _;omega)
    rw [cons_set]
    refine ⟨W,k,?_,?_⟩
    · change _ = a.1.2+ds.length at c
      rw [List.length_cons,← add_assoc,add_right_comm]
      exact c
    change (fee H n t (deposit σ γ x) + spent H n a (ds.map (deposit σ γ))) + _ ≤ _
    rw [List.length_cons,add_mul,one_mul]
    change spent H n a _ + _ ≤ _ at p
    omega

end

end NR53.OrderTree.Log.Renew
