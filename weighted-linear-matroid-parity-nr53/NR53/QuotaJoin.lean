import NR53.QuotaTrade
import NR53.DuoAppend

/-! The stack for a forest has a linear number of records. Keep a reserve at each root for a possible parent. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Phys.Reader.Collect
open Roll Finset Matrix Skew Skew.Hubs Front Wedge Wedge.Spin Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r π : Fin n → ℤ} {h h' : Fin n → Pile F} {j i k : Fin n} {L G : Set (Fin n)}
  {a b root : Fin n → Fin n} {A B C : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
  {u v : Fin n → Fin n → F} {x y : Fin n → F}
  {M N : (Fin n → F) →ₗ[F] (Fin n → F)}
  {d : Plate F n} {P Q P₁ Q₁ : FamilyOut F (Fin n)} {t : ℕ}
  {α β : Spin.Structure (Fin n)}
  {A₀ A₁ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {K : Form F (Fin n → F)}
local notation "V" => Fin n → F
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)
variable [DecidableEq F] {z : Layer F} {S : Set (Fin n)}
  {T : Fin n → FamilyOut F (Fin n)} {b₀ b₁ b₂ : Replace.Packet F} {e : ℕ}
open Spin.Fold
variable {xs ys zs : List (Slip F (Fin n))}
variable {γ : Fin n → Bool}
open Packing

def CompactTape (γ : Fin n → Bool) (a : Fin n → Fin n) (h : Fin n → Pile F)
    (S : Set (Fin n)) (b₀ b₁ : Replace.Packet F) :=
  ∃ xs, Chain n b₀ b₁ xs ∧ Under (a ⁻¹' S) xs ∧ ample xs ∧ Exposes a S h xs ∧
    sizeTwo xs + quota γ h S ≤ 10*extent (a ⁻¹' S)

theorem sizeTwo_branch (f : Under L xs) (g : Under G ys) (d : Disjoint L G) :
    sizeTwo (xs++ys) = sizeTwo xs + sizeTwo ys := by
  rw [sizeTwo,sizeTwo,sizeTwo,side_by_side f g d,short_append (Fold.below f) (Fold.below g) d,
    List.length_append]

theorem AtHead.reattach (m : AtHead z a p h S j d t)
    (r : d.Inside s j (part a j) P) (o : ∃ i ∈ part a j, i ≠ j)
    (tr : Bands.Tree γ h (part a j) j)
    (v : CompactTape γ d.pin d.old (centers d.pin (part a j)) b₀ b₁)
    (u : CompactTape γ a h (S \ {j}) (push z b₁) b₂) :
    CompactTape γ a h S b₀ b₂ := by
  obtain ⟨xs,c,g,q,w,l⟩ := v
  obtain ⟨ys,c',g',q',_,l'⟩ := u
  rw [m.cover r] at g l
  have j₀ : Under (part a j) (flag a j d t::xs) := by
    intro z b
    rcases List.mem_cons.mp b with rfl|k
    · exact ⟨m.fixed,Set.Subset.refl _⟩
    exact g _ k
  have a₀ : ample (flag a j d t::xs) := by
    intro z b
    rcases List.mem_cons.mp b with rfl|k
    · exact o
    exact q _ k
  refine ⟨_,(c.push m).next c',?_,?_,one_group m.mem g',?_⟩
  · intro v e
    rcases List.mem_append.mp e with y|y
    · exact ⟨(g' _ y).1,fun _ h => ((g' _ y).2 h).1⟩
    exact ⟨(j₀ _ y).1,fun _ h => m.here ((j₀ _ y).2 h)⟩
  · intro z b
    exact (List.mem_append.mp b).elim (q' _) (a₀ _)
  have d : Disjoint (a ⁻¹' (S \ {j})) (part a j) :=
    Set.disjoint_left.mpr fun _ g h => g.2 h
  rw [sizeTwo_branch g' j₀ d,extent_take m.mem,quota_take m.mem]
  have y := m.trade r tr o j₀ a₀ w l
  omega

end NR53.Phys.Reader.Collect
