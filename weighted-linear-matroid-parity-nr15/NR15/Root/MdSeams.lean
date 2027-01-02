import NR15.Root.MdPainted
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested
open Matrix Finset Module Skew Branched
open Wedge.Recover Ledger Ledger.Masks Ledger.Masks.Palette Ledger.Columns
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


open Replace.Adaptive
open scoped Classical
variable {Δ : Finset (Fin n)} {y : Ext F (Fin n → F)}


variable {n₀ : Notice F} {x₁ : Agenda.Files} {base : V → ℕ} {ω κ : Replace.Packet F}
  {f j : Mem Bool} {σ : Fin n → Bool} {c₀ c₁ : Call F} {x' y' : Grid F}
  {u : ℕ} {Z₀ : List (Fin n)} {H₀ : Form F (Fin n → F)}



open NR15.Root.Weave NR53.Phys NR53.Repair.Actual
variable {s₁ s₀ s' : Fin n → Bool} {g₁ : V} {o : ℕ}


variable [NeZero n] {ν : Replace.Packet F} {x : Grid F}
open Agenda
open NR15.Root.Slice NR15
variable {N₂ H₂ b₀ t₁ t₂ : ℕ}
variable (v : Paints x₁ f j κ ω ν B D Δ s')
include v


theorem Paints.at_index (p : o < ν.1) :
    (∃ q < κ.1, displace x₁ q = o) ∨ (∃ q < ω.1, displace x₁ (κ.1+q) = o) := by
  obtain ⟨k,h,r⟩ := v.onto o (p.trans_eq v.count)
  by_cases d : k < κ.1
  · exact .inl ⟨k,d,r⟩
  rw [v.size] at h
  exact .inr ⟨k - κ.1,by omega,by rw [Nat.add_sub_of_le (le_of_not_gt d),r]⟩

theorem Paints.depth
    (q : NR15.Root.Slice.Depth n κ (NR15.Root.Weave.marked N₂ H₂ b₀ (Bands.colors n f) κ) t₁)
    (r : NR15.Root.Slice.Depth n ω (NR15.Root.Weave.marked N₂ H₂ b₀ (Bands.colors n j) ω) t₂) :
    NR15.Root.Slice.Depth n ν (NR15.Root.Weave.marked N₂ H₂ b₀ s' ν) (t₁+t₂) := by
  intro i
  refine le_trans ?_ (Nat.add_le_add (q i) (r i))
  refine le_trans ?_ (Nat.add_le_add (card_image_le (f:=displace x₁))
    (card_image_le (f:=fun k => displace x₁ (κ.1+k))))
  refine le_trans ?_ (card_union_le _ _)
  apply card_le_card
  intro l u
  obtain ⟨m,h,y⟩ := mem_filter.mp u
  apply mem_union.mpr
  rcases v.at_index (mem_range.mp m) with ⟨k,d,rfl⟩|⟨k,d,rfl⟩
  · have p := v.active k d
    exact .inl (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr d,
      p.exact.mpr h,by rw [p.area];exact y⟩,rfl⟩)
  have p := v.cold k d
  exact .inr (mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr d,
    p.exact.mpr h,by rw [p.area];exact y⟩,rfl⟩)

def Apart (χ : Fin n → Bool) (κ : Replace.Packet F) (δ : Fin n → Bool)
    (ω : Replace.Packet F) :=
  ∀ k < κ.1, ∀ l < ω.1, Old.area n κ k = Old.area n ω l →
    NR15.Root.Weave.imprint χ κ k ≠ NR15.Root.Weave.imprint δ ω l

theorem Paints.short
    (q : Coat.Short (Bands.colors n f) κ) (r : Coat.Short (Bands.colors n j) ω)
    (sep : Apart (Bands.colors n f) κ (Bands.colors n j) ω) :
    Coat.Short s' ν := by
  intro a p b t e l
  have far (k) (u : k < κ.1) (l) (h : l < ω.1)
      (s : Old.area n ν (displace x₁ k) = Old.area n ν (displace x₁ (κ.1+l)))
      (y : s' (Old.pin n ν (displace x₁ k)) = s' (Old.pin n ν (displace x₁ (κ.1+l)))) :
      False := by
    have i := v.active k u
    have z := v.cold l h
    apply sep k u l h (i.area.trans (s.trans z.area.symm))
    rw [i.grade,z.grade]
    simp only [NR15.Root.Weave.imprint,s,signs,y]
  rcases v.at_index p with ⟨i,u,rfl⟩|⟨i,u,rfl⟩ <;>
    rcases v.at_index t with ⟨k,h,rfl⟩|⟨k,h,rfl⟩
  · have y := v.active i u
    have z := v.active k h
    have a := y.area.trans (e.trans z.area.symm)
    exact congrArg _ (q i u k h a ((y.different z a).mpr l))
  · exact (far _ u _ h e l).elim
  · exact (far _ h _ u e.symm l.symm).elim
  have y := v.cold i u
  have z := v.cold k h
  have a := y.area.trans (e.trans z.area.symm)
  rw [r i u k h a ((y.different z a).mpr l)]

theorem Paints.total : ν.1 = κ.1 + ω.1 := v.count.trans v.size

theorem Paints.heights (o) (t : o < ω.1) :
    #(Bands.rows s' (Old.area n ω o)) ≤ #(Bands.rows (Bands.colors n j) (Old.area n ω o))+2 := by
  have p := v.cold o t
  have h := p.drift
  rw [← p.area,NR15.Root.Needles.rows_eq,NR15.Root.Needles.rows_eq] at h
  omega

end NR53.Wedge.Spin.Deferred.Nested
