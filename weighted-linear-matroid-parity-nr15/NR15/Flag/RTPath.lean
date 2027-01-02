import NR15.Tier.QiSpace
import NR53.RouteSpan

/-! Charge a path containing the entire response label.  A contraction to
the scalar part can be dropped throughout this path because all remaining
inputs are empty.  No minimality of the response is required. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.RT
open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Skew NR15.Height NR15.Tier.Track Module
open Finset
open scoped Classical
variable {F I : Type} [Field F]
local notation "V" => I → F
local notation "D" => Wedge.Ext F (I → F)
variable {θ η : Option ℤ} {a b l w u d : ℤ}
  {p q s π ρ : I → ℤ} {X Y Z : List I}
variable [DecidableEq I] [Fintype I]
variable {x y z : Wedge.Ext F (I → F)} {A : Form F (I → F)} {L : Set I}
  {α β : Spin.Structure I} {H : Form F (I → F)}
  {B E : Wedge.Ext F (I → F) ≃ₗ[F] Wedge.Ext F (I → F)}
  {κ : Archive F I} {c : ℕ → Option ℤ} {m n t : ℕ}
  {P : FamilyOut F I} {r : Bool}

theorem even (h : Pick α X) : Even X.length := by
  induction h with
  | void | empty => exact ⟨0,rfl⟩
  | full => exact ⟨1,rfl⟩
  | both _ _ a b => rw [List.length_append]; exact a.add b
  | high _ a => exact a

theorem space (h : Exposure p s w b x y) (o : ∀ i, s i % 2 = 1)
    (e : b % 2 = 0) (θ : Option ℤ) : Space θ p (5*w) x := by
  have g := h.polys
  clear h
  induction g with
  | zero => exact .zero
  | add _ _ c d => exact c.add d
  | scale r _ c => exact c.scale r
  | leaf X n a t =>
    exact (Space.init F θ p X (even_count o (X:=X) (by rwa [t]))).grow (by omega)

theorem base (h : Built r α π p s P B) (o : ∀ i, s i % 2 = 1)
    (u : Pick α X) (θ : Option ℤ) :
    Space θ p (5*weight π X) (wipe (raw B X)) := by
  obtain ⟨_,q⟩ := (h.reads (weight π X) (weight s X) (raw B X)).mpr ⟨_,u,rfl,rfl,rfl⟩
  exact wipe_space (space (h.good.sound.bound q).1 o (mod_two _ o _ (even u)) θ)

/-- Only ancestors of the whole label may carry cuts. -/
def Along (κ : Archive F I) (c : ℕ → Option ℤ) (X : List I) :=
  ∀ k, c k ≠ none → ∀ i ∈ X, κ.zone k i

theorem zero_score (h : Kept κ.Known r m α π p s P B)
    (z : ∀ k, m ≤ k → k < m+α.nodes → c k = none) (θ : Option ℤ) :
    score (beginAt κ) c α m θ = 0 := by
  induction h generalizing θ with
  | void | pair => rfl
  | merge _ _ _ a b =>
    simp only [Structure.nodes] at z
    rw [score,a (fun k x y => z k x (by omega)),b (fun k x y => z k (by omega) (by omega)),zero_add]
  | raise _ _ _ _ _ _ _ _ _ _ _ a =>
    simp only [Structure.nodes] at z
    rw [score,z _ (by omega) (by omega),a (fun k x y => z k x (by omega))]
    simp [earn,meet,Height.gap]
  | adjust _ _ _ a => exact a z θ

theorem away (h : Kept κ.Known r m α π p s P B)
    (v : Along κ c X) (i : I) (t : i ∈ X) (j : i ∉ α.zone) (θ : Option ℤ) :
    score (beginAt κ) c α m θ = 0 := by
  apply zero_score h
  intro k f g
  by_contra b
  have a := h.taped.span
  exact j (a.inside k f g _ (v k b _ t))

end NR15.Flag.RT
