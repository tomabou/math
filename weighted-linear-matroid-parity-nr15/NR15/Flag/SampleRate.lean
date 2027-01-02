import NR15.Flag.SampleBounds
import NR15.Flag.CanvasBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux.Station.Menu
open NR53 NR15.Run NR15.Root.DNS NR15.Flag.Numerical Finset Module
open NR15.Flag.Ordered Bundle Crossing Weave Sluice
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {N : ℕ}
    {i j k l n m o p t r h K L u M : ℕ} {δ : ℝ}
    {ι : Type} {T : ι → ℝ}
    {s : Fin N → ℤ} {uid : Fin N → ℕ}
    {c back : Bool}

variable {A : ℕ → Node F N} {D : ℕ → Stroke F N}
    {B C : Node F N} {e : Stroke F N} {P : Page F}
    {x : Lace.Source F} {z : Script F} {W : Mem (Page F)}


variable {U : Set ℕ} {row : Ids}


open NR53.Phys NR53.Phys.Bands NR53.Front NR15.Tier
variable {y : Cabinet F} {p₀ : Level.Sound N y} {q : Fold.Slot y} {d : Bool}
    {Ψ : ℕ → Dual F (Fin N → F)} {G : Grid F}
namespace Sample

variable {col : Ids}
local notation "issue₀" => (((Stroke.entry e,P,Node.list C),(row,col),h,l) : Docket F)
local notation "view₀" => (sheet (issue₀,G))
local notation "trial₀" => (ask (Prod.fst view₀))

variable {N₀ R S h₀ J₀ : ℕ} {ξ : Mem ℕ} {X : Ids} {Z : Finset (Fin N)}
    (σ : Cloth.Scale N₀ R h₀ S L)
    (w : Cloth.Costed p₀ q J₀ e P)
    (n₀ : Fold.Names X Z)
    (low : 36*J₀+12 ≤ S)
    (dims : N ≤ N₀)
    (deep : 0 < h₀)

include σ w n₀ low dims deep

theorem rate
    (len : l+1 ≤ L)
    (z : Z.Nonempty)
    (small : Z ⊆ Fold.Body p₀ q)
    (start : #(Bundle.pool B.list false) ≤ Ridge.rows p₀ q false)
    (last : C.list.1.1 ≤ Ridge.rows p₀ q false)
    (tests : (Torch.audience q d).1 ≤ S*h₀) :
    Bounds B e C P (Mix.applyIds ξ X) (Torch.audience q d)
      (S*h₀) l (S*Ridge.rows p₀ q false) L := by
  let n := Ridge.rows p₀ q false
  have a : 0 < n := Ridge.rows_pos ..
  have y : X.1 ≤ n := n₀.card.trans_le (card_le_card small)
  have b : n ≤ N₀ := (card_le_univ (Fold.Body p₀ q)).trans
    ((Fintype.card_fin _).trans_le dims)
  have v : Ridge.piece p₀ q false ≤ 3*n := by
    unfold Ridge.piece
    have g : #(Ridge.fringe p₀ q false) ≤ n := card_le_card Ridge.sparse
    omega
  have e₁ := (w.price false).trans (Nat.mul_le_mul_left _ v)
  have e₂ := (w.size false false true).trans (Nat.mul_le_mul_left _ v)
  have t : (36*J₀+12)*n ≤ S*n := Nat.mul_le_mul_right _ low
  rw [Nat.add_mul,Nat.mul_assoc] at t
  rw [← Nat.mul_assoc,Nat.mul_comm J₀ 3,Nat.mul_assoc] at e₁ e₂
  refine ⟨(show 12 ≤ S by omega).trans (Nat.le_mul_of_pos_right _ deep),tests,?_,?_,?_,?_,
    (Nat.add_le_add_right (logFactor_mono (Nat.mul_le_mul_left _ b)) _).trans σ.levels,len,?_⟩
  · exact (card_pos.mpr z).trans_eq n₀.card.symm
  · change X.1+3 ≤ S*n;omega
  · change #(Bundle.pool B.list false) + e.effort false + 2 ≤ S*n
    change _ ≤ n at start;omega
  · change (select P false false true).1 ≤ S*n;omega
  exact last.trans (Nat.le_mul_of_pos_left _ σ.pos)
end Sample
end NR15.Flag.Aux.Station.Menu
