import NR15.Handoff.Shape

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Handoff

open NR53 Matrix Finset NR53.Wedge NR53.Phys NR53.Front NR53.Repair
open NR15.Ridge NR15.Volume NR15.Journal
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d t H N h J u l b k j₀ i₀ : ℕ}
 {i j a : Fin n} {S C U : Set (Fin n)} {g g' : Fin n → Fin n}
 {G K : Matrix (Fin n) (Fin n) F} {x y : Fin n → F} {γ : Fin n → Bool}
 {A B V W : Grid F} {p : Mouth.Scale} {z z' : Cabinet F} {f : Mem Bool} {r : Ids}
 {ι : Type*} {T : ι → ℝ} {δ : ℝ}

variable {χ : Fin n → Bool} {X : List (Fin n)} {κ : Spin.Archive F (Fin n)} {c : Deck F n}
  {σ : Fin n → ℤ} {L L' : List (Stroke F n)} {m₀ : Mem ℕ} {v : ℝ}

variable {Y : ℕ → Fin n → F} {Q b₀ : ℕ}


/-- The part of the bill shared by all uses of the same interval is bounded by Q. -/
structure Covered (δ : ℝ) (p : Mouth.Scale) (χ : Fin n → Bool) (b t H N h J Q : ℕ)
    (G : Matrix (Fin n) (Fin n) F) (s : Call F) (U : Set (Fin n)) : Prop where
  shape : Shape p χ b H N h J
  fits : t ≤ H
  exactSize : count s = n
  log : 0 ≤ δ
  base : N*(t+1) ≤ Q
  actions : ∀ u l, Space p χ u l t H N h J → ∀ (A : Grid F) Y,
    Mouth.Lists A u l Y →
    Mouth.Lists (use s u l A) u l (fun k => G *ᵥ Y k) ∧
      PaidAt δ (ask s u l A) (bid δ N H (Q + min (u*l) (l + Mouth.mass p U)))

theorem cover (d₀ : 0 ≤ δ) (q : Story χ z z' m₀ L G t)
    (g₀ : Mouth.live (Avenue.future (deck n z') L) ⊆ U) (y₀ : Mouth.mass p U ≤ 2*p.2.2)
    (w₀ : Volume.End κ (deck n z') c L' χ (leafPrice n z') σ) (X : List (Fin n))
    (s₀ : Shape p χ b H N h J) (k₀ : t ≤ H)
    (e : charge p h κ X z z' c σ L L' J N t ≤ Q) :
    Covered δ p χ b t H N h J Q G (request p n t H z z' m₀) U := by
  refine ⟨s₀,k₀,rfl,d₀,(Nat.le_add_right ..).trans e,?_⟩
  intro u l m A Y y
  have h₁ : Mouth.mass p (Mouth.live (Avenue.future (deck n z') L)) ≤ Mouth.mass p U :=
    Mouth.monotone g₀
  obtain ⟨e₁,e₂⟩ := q.apply d₀ (h₁.trans y₀) w₀ X m y
  refine ⟨e₁,e₂.mono (bid_mono d₀ s₀.height ?_)⟩
  unfold charge at e
  unfold Volume.units Volume.usage
  omega

variable {s : Call F}

theorem Covered.grid (q : Covered δ p χ b t H N h J Q G s U)
    (e : Space p χ u l t H N h J) (w : Mouth.Lists A u l Y) (x₀ : u*l ≤ k) :
    Mouth.Lists (use s u l A) u l (fun i => G *ᵥ Y i) ∧
      PaidAt δ (ask s u l A) (bid δ N H (Q+k)) := by
  obtain ⟨v₁,v₂⟩ := q.actions _ _ e A Y w
  exact ⟨v₁,v₂.mono (bid_mono q.log q.shape.height (Nat.add_le_add_left
    ((min_le_left ..).trans x₀) _))⟩


end NR15.Handoff
