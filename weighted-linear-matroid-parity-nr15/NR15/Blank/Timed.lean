import NR15.Blank.Passage
import NR15.Tier.DaStorm
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Lobby

open NR53 NR53.Branched NR53.Branched.UpperFile
open NR53.Wedge NR53.Wedge.Spin NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Nested
open NR53.Phys NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Forest
open NR15.Root NR15.Root.Slice NR15.Root.Weave Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n N H a b i j k m p q s : ℕ}
  {χ ψ : Fin n → Bool} {L U V : Set (Fin n)} {v : Bool} {ζ : Fin n}
  {μ ν : Replace.Packet F} {c d : Upper (Fin n)}

open NR53.Repair.Actual.Middle.Veil.Pinnacle.Express
variable [NeZero n] {ρ φ : Fin n → Fin n} {w : Set (Fin n) → Bool → Prop}
  {l h : ℤ} {α β : Spin.Structure (Fin n)}

variable {e f : Fin n ≃ Fin n} {g : Upper (Fin n)} {τ : Fin n → Fin n}
  {θ : Fin n → Bool} {κ : Replace.Packet F} {r r' r'' t t' t'': ℕ}

open NR53.Wedge.Spin.Deferred.Ledger Cut

theorem score_le (N H a : ℕ) (χ : Fin n → Bool) (L : Set (Fin n)) (v : Bool) :
    score N H χ L v ≤ (↑(mass (Slice.sort N H a) χ L):ℤ) + N := by
  rw [dark_mass]
  unfold score Slice.sort
  dsimp
  have g : 0 ≤ (N:ℤ) := by positivity
  cases v <;> simp <;> linarith

theorem small (e : mass (Slice.sort N H (a+1)) χ L ≤ N*(a+1))
    (u : a+2 ≤ b) : ¬charged N H b χ ∅ L v := by
  rintro (g|g)
  · have l := score_le N H (a+1) χ L v
    have m := Nat.mul_le_mul_left N u
    rw [Nat.mul_add, Nat.mul_one] at e
    rw [Nat.mul_add] at m
    omega
  · exact g (by simp)

theorem owners {I : Type} [Fintype I] [DecidableEq I] {B : Base I n}
    {D : I → Act F n} {e₀ : Fin n ↪ Fin n} {π π' σ σ' : Fin n → ℤ}
    (v : Synced e₀ B D c ρ π σ) (p : Synced e₀ B D d φ π' σ')
    (i : Fin n) (y : i ∈ d.hidden) : φ i = ρ i := by
  obtain ⟨g,h⟩ := p.all i y
  obtain ⟨_,_,_,w⟩ := v.hit g
  obtain ⟨_,_,_,z⟩ := p.hit g
  exact e₀.injective ((z.pin i ((z.zone i).mp h)).trans (w.pin i ((w.zone i).mp h)).symm)

variable {gate : Set (Fin n) → Prop}

theorem Clocked.cross (h : Clocked c d μ ν χ gate t) (s : c.Separate)
    (u : ∀ i ∈ d.hidden, φ i = ρ i) (w₀ : ∀ L, gate L → mass (Slice.sort N H (a+1)) χ L ≤ N*(a+1)) :
    Passage N H a (Equiv.refl _) c ρ μ χ d φ ν χ 0 (2*t) := by
  have b : ∀ i, i ∈ d.hidden ↔ i ∈ c.hidden := by
    intro i
    constructor
    · intro j
      obtain ⟨_,_,e,k⟩ := source j
      obtain ⟨_,q⟩ := h.back _ _ e
      exact q.below k
    · intro j
      obtain ⟨_,_,e,k⟩ := source j
      obtain ⟨_,q,_⟩ := h.forward _ _ e _ k
      exact q.below k
  refine ⟨b,?_,?_,?_⟩
  · intro l β v
    obtain ⟨o,q⟩ := h.back _ _ v
    refine ⟨o,β,q,rfl,fun i j => ⟨(h.both q v j).trans (by omega),?_⟩⟩
    rw [u i (v.below j)];rfl
  · intro i j
    obtain ⟨_,_,v,m⟩ := source j
    obtain ⟨_,q⟩ := h.back _ _ v
    have g := abs_le.mp (h.both q v m)
    have a₀ := abs_le.mp (h.left q v m)
    rw [Equiv.refl_apply]
    omega
  · intro x y i
    have g := h.bound (charged N H x χ ∅) (fun L _ j => small (w₀ L j) y) i
    unfold dues ledger
    rw [Equiv.refl_apply]
    by_cases k : i ∈ d.hidden
    · obtain ⟨_,_,v,m⟩ := source k
      obtain ⟨_,q⟩ := h.back _ _ v
      have a₀ := abs_le.mp (h.left q v m)
      rw [added_at h.separate v m,added_at s q m,u i k]
      split <;> omega
    · rw [added_clear k,added_clear (mt (b i).mpr k)]
      omega


end NR15.Flag.Lobby
