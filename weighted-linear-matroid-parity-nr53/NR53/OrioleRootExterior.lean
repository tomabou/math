import NR53.OrioleRootFrame

/-! The gate and its singleton have an empty stack, so the equality view outside the working zone needs no additional cells. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Module Skew Skew.Hubs Front Phys Wedge Wedge.Recover Wedge.Spin
open Phys.Reader Phys.Reader.Collect Phys.Roll Spin.Deferred
open scoped Classical
variable {F E G U : Type} [Field F] [DecidableEq F] [DecidableEq E]
  {n m t e : ℕ} {L M S T : Set (Fin n)} {j i k : Fin n}
  {s p π : Fin n → ℤ} {J K : Finset E}
  {A A' : Tagged F (Fin n) (Fin (m+n))} {Q : Fin n → Tagged F (Fin n) (Fin (m+n))}
  {P P' : FamilyOut F (Fin n)} {B : Plate F n}
  {a root : Fin n → Fin n} {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {c : Stock F} {t₁ : Palette n m} {u g : Fin n → Pile F}
  {C D : Matrix (Fin n) (Fin n) F} {f f' : Fin n → Fin n → F}
  {z : Layer F} {b₀ b₁ b₂ : Replace.Packet F}
  {X Y : Upper (Fin n)}
local notation "V" => Fin n → F
local notation "W" => Ext F (Fin n → F)
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable {x y : Ext F (Fin n → F)}
    {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
variable {w : Casting n m}
variable {x₀ : Cabinet F} {I : Type*} {T₀ : I → ℝ}
variable [Fintype U] {D₀ : Family F (Fin n) U}
  {R : Hubs D₀ G} {S₀ : Set G} {δ : ℝ} {p₀ : Recovery.Book.Solver F}
  {H N d : ℕ} {pieces : G → FamilyOut F (Fin n)}
  {Q₀ : G → Tagged F (Fin n) (Fin (m+n))}
open NR53.Branched.UpperFile Ordinary Recovery.Extract Substitute.Pool
variable {u₀ : Mem ℕ} {y₀ : Tableau F} {r : ℕ} {l : Answer} {b : Addr}
  {g₀ : Fin n → Prop} {q₀ : Fin n → Fin n} {k₀ : ℕ}
  {e₀ : ↥(chosen r l.2) → Fin n} {v : Recovery.Extract.Readout F} {o : NR53.Interval.Request F}
  {shape : Fin n → Spin.Structure (Fin n)} {span₀ : Fin n → ℕ}
open Packing
variable {opt : ℕ × ℕ × Bool} {machine : Stock.Engine F k₀ δ}
  {q : Selection r} {ℓ : Layout m q n} {T₁ : Set (Fin n)}
open NR53.Interval
variable {N₀ K₀ : ℕ} {E₀ E₁ Z : Selection m} {a₀ : Stock.Launch F}
open Rack
variable {B₀ : ℕ} {Ω : Form F (Fin n → F)}
variable {A₂ : Mat F r m} {cost : Fin m → ℤ} {D₂ : Prices r e}
variable {z₀ : Depot F} {P₀ : G → FamilyOut F (Fin n)}
  {g₁ : ↥(chosen r l.2) → Fin n}
  {τ : Reprice.Task (Ordinary.Name m (chosen r l.2)) n}
  {S₁ T₂ : Selection r} {J₁ J₂ : Selection m}
  {f₁ : ↥S₁ → Fin n} {d₁ : IndexStack F}
open scoped symmDiff

namespace Bottom

theorem still (a₁ : Branched.Chart A₂ cost (chosen m l.1) (chosen r l.2) D₂ z₀ R P₀ g₀ q₀ g₁) (src : Source A₂ cost (chosen m l.1) (chosen r l.2) τ C s z₀)
    (i : Fin n) (u : i ∉ Stock.scope R (others R g₀)) :
    (piles n (start z₀ 0) i).2.1 = 0 := by
  have g : g₀ (Wedge.home R i) := Classical.byContradiction u
  exact (src.filed.trace.depth i).head.mp
    (a₁.flat i (protected_of_home a₁.aux.single i g))

end Bottom

/-! A badge for an original pair is exactly membership in one of its two stored leg addresses. -/
section
variable {key : Fin m} {τ₁ : Reprice.Task (Ordinary.Name m q) n}
namespace Mark

theorem ticket_iff (i : Fin n) (key : Fin m) :
    ticket τ₁ i key ↔ i ∈ legs (layout τ₁) key := by
  change τ₁.name i = Sum.inl key ↔ _
  rw [in_legs]
  constructor
  · intro h
    rcases τ₁.pairs i h with t|t
    · exact ⟨false,t.symm⟩
    · exact ⟨true,t.symm⟩
  rintro ⟨b,rfl⟩
  simp [layout,Reprice.Task.name]

theorem same_ticket (g : ticket τ₁ i key) (j : Fin n) :
    j ∈ legs (layout τ₁) key ↔ Recording.label τ₁ j = Recording.label τ₁ i := by
  rw [← ticket_iff]
  change τ₁.name i = Sum.inl key at g
  change τ₁.name j = Sum.inl key ↔ τ₁.snd (τ₁.name j) = τ₁.snd (τ₁.name i)
  rw [← g]
  exact ⟨congrArg _,fun b => by simpa using congrArg τ₁.name b⟩

theorem ticket_mem (L : Set (Fin n)) :
    ∀ i ∈ L, ∀ k, ticket τ₁ i k → i ∈ legs (layout τ₁) k :=
  fun _ _ _ h => (ticket_iff _ _).mp h

/-! A visible fibre of the current saved pin map still has exactly the original two legs. The chosen representative may be either one. -/
def Exposed (ℓ : Layout m q n) (root : Fin n → Fin n) (L : Set (Fin n)) (c : Stock F) :=
  ∀ i ∈ L, c.virtual i.val ≠ true →
    ∃ k, IsPair ℓ root {i | c.virtual i.val = true} (root i) k

theorem exposed (fix : ∀ i, root (root i) = root i)
    (marks : ∀ i, c.virtual i.val = c.virtual (root i).val)
    (entries : ∀ i ∈ L, ∃ k, ticket τ₁ i k)
    (fibres : ∀ i ∈ L, c.virtual i.val ≠ true → ∀ j,
      root j = root i ↔ Recording.label τ₁ j = Recording.label τ₁ i) :
    Exposed (layout τ₁) root L c := by
  intro i h e
  obtain ⟨k,y⟩ := entries i h
  refine ⟨k,fun z => e ((marks i).trans z),fix i,?_⟩
  ext j
  exact (same_ticket y j).trans (fibres i h e j).symm

end Mark
end

end NR53.Branched.Rescan.Period
