import FastLDMI.Audit.MassHigh.Loop

/-! # Price magnitude bounds for both high commands -/

open Matrix Finset LDMI LDMI.Check Sum
namespace FastLDMI.Audit.Mass
open Global Global.Marked Numeric Numeric.Dynamic Polar Arbor Scaling
noncomputable section
set_option maxHeartbeats 110000
set_option synthInstance.maxSize 2400
set_option maxRecDepth 3000
variable {T I K W : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I]
    [Field K] [DecidableEq K] {A : Mat (Axes T I) K} {α : I → ℤ}
    {B : Numeric.Tree T W} {y : Numeric.Face T I K}
    {X : Store (Axes T I) K} {L G : Square T I K}
    {D : Distance.MatrixD (Axes T I) W}
    {N R τ τ₁ fee n : ℕ} {data : Data T I} {q : Cap}
    {t : Finset T} {d : Finset I} {c : Controller T I K} {C : Cargo T I K}

open Doubling
variable {c₀ : Controller (Fin n) I K} {x₀ x₁ x₂ : Packet (Fin n) I K}
    {data₀ : Data (Fin n) I} {C₀ : Cargo (Fin n) I K}
    {A₀ : Mat (Axes (Fin n) I) K} {B₀ : Numeric.Tree (Fin n) W}
    {D₀ : Distance.MatrixD (Axes (Fin n) I) W}
    {y₀ : Numeric.Face (Fin n) I K}
    {X₀ : Store (Axes (Fin n) I) K} {L₀ : Square (Fin n) I K}


theorem cover {a b : ℤ} {k : ℕ} (u : k ≤ N)
    (h : a ≤ b + (k:ℤ)*(16*(N:ℤ)^2)) : a ≤ b + 32*(N:ℤ)^3 := by
  apply h.trans
  apply add_le_add_right
  calc
    _ ≤ (N:ℤ)*(16*(N:ℤ)^2) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast u) (by positivity)
    _ = 16*(N:ℤ)^3 := by ring
    _ ≤ _ := by gcongr;norm_num

theorem from_budget (h : Budget c₀ data₀ N R τ τ₁ fee) :
    High (Marked.high c₀ data₀) W data₀ N R where
  watch := by
    intro A α B D y X G C v _ r f _ b large fresh p j run
    have u := watch_small h v r f b large fresh (C:=C) run
    exact cover (k:=1) h.positive (by simpa using u)
  batch := by
    intro A α B D y X G C v _ r f c b large seen strict p j run
    rcases c with ⟨⟨i⟩,a,_⟩ | ⟨_,ready⟩
    · have := (a i).symm.trans (seen i)
      contradiction
    obtain ⟨L,t,e⟩ := f
    change G = table y.chart L at e
    subst G
    have o := Ready.intro v r b t
    obtain ⟨z,k,big,v⟩ :=
      bound_loop h o (ready large) seen strict (q:=start) (Nat.pow_pos data₀.large)
    have eq := batch_det (data₀:=data₀) h.deterministic α
      (show batchOp c₀ α data₀ (ship y X L C) p j from run)
      (show batchOp c₀ α data₀ (ship y X L C) z (4+k+1) from ⟨_,big,rfl⟩)
    rw [eq.1]
    have width := h.terms
    rw [Axis.length_eq] at width
    exact cover ((card_le_univ _).trans width) v

end
end FastLDMI.Audit.Mass
