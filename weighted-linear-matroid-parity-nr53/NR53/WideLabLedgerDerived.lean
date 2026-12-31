import NR53.WideLabLedgerFilled

/-! A valid upper display has a unique placeholder at each hidden coordinate. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred
open Matrix Finset Module Skew
open scoped Classical
namespace Ledger
variable {F : Type} [Field F] [DecidableEq F]
  {n m : ℕ} {L S : Set (Fin n)} {p s : Fin n → ℤ} {a b i j : Fin n}
  {M : (Fin n → F) ≃ₗ[F] (Fin n → F)}
  {A Z : Form F (Fin n → F)} {G : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {r t ℓ : ℕ} {l : ℤ} {u : Ids} {flags : Mem Bool}
  {Y X : Type} {J : Type*} {T : J → ℝ}
variable {d : Patch F} {y : Leaf F} {p₀ : Mem ℤ}
open Branched
variable {α : Addresses} {e : Fin m ↪ Fin n} {f : Fin t ↪ Fin m} {σ : Fin m → Bool}
variable {o : Order F} {v : Log F} {w : J → Order F}
variable {V : Type} [Fintype V] {g : V} {b₀ : ℕ}
variable {B : Base V n} {D : V → Act F n} {k : ℕ}
open Crop
variable {c : Upper (Fin m)} {β : Spin.Structure (Fin m)}
  {ρ φ ψ : Fin m → Fin m} {π χ τ χ₁ : Fin m → ℤ} {H : Form F (Fin m → F)}
  {c' : Upper (Fin t)} {ρ' : Fin t → Fin t} {π' χ' : Fin t → ℤ}
variable {D' : V → Act F n} {Z₀ W : List (Fin m)}
variable {i₀ j₀ a₀ b₀ : Fin m} {d₁ : Act F n} {d₂ : Act F m}
open Wedge.Recover
variable [DecidableEq V]
variable {p₁ : ℕ} {τ₀ : Fin n → Fin p₁ → Prop} {P : V → Tagged F (Fin n) (Fin p₁)}
  {π₀ : Fin n → ℤ} {γ : V → Spin.Structure (Fin n)}
  {U : V → Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {Γ : V → Spin.Structure (Fin m)}
  {U₀ : V → Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
  {δ₀ : V → Act F m} {j₁ : V → Fin m}
local notation "Op" => Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)
variable {r₀ : Bool} {a₁ : Upper (Fin m)} {l₀ l₁ : List V} {I₀ I₁ : Set V}
  {Q Q' : FamilyOut F (Fin m)}
  {A₀ A₁ G₀ G₁ : Ext F (Fin m → F) ≃ₗ[F] Ext F (Fin m → F)}
variable {a₂ : Spin.Structure (Fin m)} {S₀ S₁ : Finset V}
  {π₁ χ₂ p₂ s₂ : Fin m → ℤ}
variable {z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀}

theorem site_unique {l' : ℤ} (v : c.Separate) (u : c.Site l β)
    (t : c.Site l' a₂) (h : i₀ ∈ β.zone) (q : i₀ ∈ a₂.zone) :
    l = l' ∧ β = a₂ := by
  induction c with
  | real => exact False.elim u
  | cut =>
    obtain ⟨rfl,rfl⟩ := u
    obtain ⟨rfl,rfl⟩ := t
    exact ⟨rfl,rfl⟩
  | merge _ _ a b =>
    rcases u with u|u <;> rcases t with t|t
    · exact a v.1 u t
    · exact False.elim (Set.disjoint_left.mp v.2.2 (u.zone h) (t.zone q))
    · exact False.elim (Set.disjoint_left.mp v.2.2 (t.zone q) (u.zone h))
    exact b v.2.1 u t
  | rise _ _ a => exact a v u t

theorem site_nonempty (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    (u : c.Site l β) : β.zone.Nonempty := by
  induction b with
  | real => exact False.elim u
  | cut _ h =>
    obtain ⟨_,rfl⟩ := u
    exact ⟨_,h⟩
  | merge _ _ _ a b => exact Or.elim u a b
  | raise _ _ _ _ _ _ _ _ _ a => exact a u
  | adjust _ _ _ a => exact a u

def Covered (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (c : Upper (Fin m)) (ρ : Fin m → Fin m) (π χ : Fin m → ℤ) :=
  ∀ l β, c.Site l β → ∃ g, Position e B D g l β ρ π χ

theorem Synced.cover (u : Synced e B D c ρ π χ) (b : Upper.Build r₀ c ρ π τ χ Q A₀) :
    Covered e B D c ρ π χ := by
  intro l β h
  obtain ⟨i,t⟩ := site_nonempty b h
  obtain ⟨g,m⟩ := u.all _ (h.below t)
  obtain ⟨l',β',y,w⟩ := u.hit g
  obtain ⟨rfl,rfl⟩ := site_unique b.separate h y t ((w.zone i).mp m)
  exact ⟨g,w⟩

/-! The visible prices and the old ones agree with one prescribed pair of labels on each component. -/
def blend (e : Fin m ↪ Fin n) (c : Upper (Fin m)) (p : Fin n → ℤ) (π : Fin m → ℤ)
    (i : Fin m) := if i ∈ c.hidden then p (e i) else π i

structure Hinged (e : Fin m ↪ Fin n) (B : Base V n) (D : V → Act F n)
    (c : Upper (Fin m)) (ρ : Fin m → Fin m) (π χ : Fin m → ℤ)
    (π₀ : Fin n → ℤ) (π₁ χ₂ : Fin m → ℤ) : Prop where
  covered : Covered e B D c ρ π χ
  ordinary : ∀ i ∈ c.zone, i ∉ c.hidden → π₁ i = π i ∧ χ₂ i = χ i
  enclave : ∀ i ∈ c.hidden, π₁ i = π₀ (e i) ∧ χ₂ i = B.side (e i)
  odd : ∀ i, χ₂ i % 2 = 1
  sign : ∀ i, χ i % 2 = 1

theorem Synced.hinged (u : Synced e B D c ρ π χ)
    (b : Upper.Build r₀ c ρ π τ χ Q A₀)
    (s : ∀ i, B.side i % 2 = 1) (o : ∀ i, χ i % 2 = 1) (π₀ : Fin n → ℤ) :
    Hinged e B D c ρ π χ π₀ (blend e c π₀ π) (blend e c B.side χ) := by
  refine ⟨u.cover b,fun i _ h => by simp [blend,h],
    fun i h => by simp [blend,h],?_,o⟩
  intro i
  by_cases h : i ∈ c.hidden
  · simpa [blend,h] using s (e i)
  simpa [blend,h] using o i

/-! Separate the hypotheses for a merge and transport through a price reassignment. -/
theorem Hinged.first
    (h : Hinged e B D (.merge c a₁) ρ π χ π₀ π₁ χ₂) (f : Disjoint c.zone a₁.zone) :
    Hinged e B D c ρ π χ π₀ π₁ χ₂ := by
  refine ⟨fun l b u => h.covered l b (.inl u),?_,
    fun i v => h.enclave i (.inl v),h.odd,h.sign⟩
  intro i m n
  exact h.ordinary i (.inl m) (fun q => Or.elim q n
    (fun u => Set.disjoint_left.mp f m (a₁.hidden_subset u)))

theorem Hinged.second
    (h : Hinged e B D (.merge c a₁) ρ π χ π₀ π₁ χ₂) (f : Disjoint c.zone a₁.zone) :
    Hinged e B D a₁ ρ π χ π₀ π₁ χ₂ := by
  refine ⟨fun l b u => h.covered l b (.inr u),?_,
    fun i v => h.enclave i (.inr v),h.odd,h.sign⟩
  intro i m n
  exact h.ordinary i (.inr m) (fun q => Or.elim q
    (fun u => Set.disjoint_left.mp f (c.hidden_subset u) m) n)

theorem Hinged.child (h : Hinged e B D (.rise l c) ρ π χ π₀ π₁ χ₂) :
    Hinged e B D c ρ π χ π₀ π₁ χ₂ :=
  ⟨h.covered,h.ordinary,h.enclave,h.odd,h.sign⟩

theorem Hinged.before (h : Hinged e B D c φ τ χ₁ π₀ π₁ χ₂)
    (o : ∀ i, χ i % 2 = 1)
    (v : ∀ i ∈ c.zone, π i = τ i ∧ χ i = χ₁ i ∧ ρ i = φ i) :
    Hinged e B D c ρ π χ π₀ π₁ χ₂ := by
  refine ⟨?_,?_,h.enclave,h.odd,o⟩
  · intro l β q
    obtain ⟨g,t⟩ := h.covered _ _ q
    exact ⟨g,t.agree (fun i m => by
      obtain ⟨a,b,d⟩ := v i (q.zone m)
      exact ⟨d.symm,a.symm,b.symm⟩)⟩
  intro i m n
  obtain ⟨a,b⟩ := h.ordinary i m n
  exact ⟨a.trans (v i m).1.symm,b.trans (v i m).2.1.symm⟩

/-! The assembled statement carries both grades and the ordered product of all lower actions. -/
def amounts (B : Base V n) (D : V → Act F n) (g : V) :=
  gap (B.axis g) (D g).pin (B.price g)

def weights (B : Base V n) (D : V → Act F n) (g : V) :=
  gap (B.axis g) (D g).pin B.side

def Derived (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (c : Upper (Fin m)) (π₁ χ₂ τ χ : Fin m → ℤ)
    (Q : FamilyOut F (Fin m)) (A₀ : Op) : Prop :=
  ∃ (β : Spin.Structure (Fin m)) (S : Finset V) (l : List V),
    Filled Γ c β S ∧ l.Nodup ∧ l.toFinset = S ∧
    Surface (τ₀ ∘ e) (remnant e B D P) (↑S : Set V) β c.hidden π₁ χ₂ τ χ
      (∑ g ∈ S, amounts B D g) (∑ g ∈ S, weights B D g)
      Q A₀ ((chain z.base U₀ δ₀ l).trans A₀)

theorem Derived.ground
    (z : Shelved e B D P τ₀ π₀ γ U j₁ δ₀ Γ U₀)
    (h : Hinged e B D (.real β) ρ π χ π₀ π₁ χ₂)
    (b : Built r₀ β π τ χ Q A₀) :
    Derived z (.real β) π₁ χ₂ τ χ Q A₀ := by
  refine ⟨β,∅,[],.real _,List.nodup_nil,rfl,?_⟩
  rw [sum_empty,sum_empty,coe_empty]
  exact (Surface.ground b h.sign).adjust h.sign h.sign
    (fun i t => by
      obtain ⟨u,y⟩ := h.ordinary i t (by simp [Upper.hidden])
      exact ⟨u.symm,y.symm,rfl,rfl⟩)

end Ledger

end NR53.Wedge.Spin.Deferred
