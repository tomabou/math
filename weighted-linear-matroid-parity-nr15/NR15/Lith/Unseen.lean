import NR15.Lith.Route
import NR53.TieLabOldLabels
open Matrix
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Lith



open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew Finset
open scoped symmDiff
variable {F : Type} [Field F] {n r p h : ℕ} {S T : Selection r} {A : Mat F r p}
  {L : Prices r h} {c w : Fin p → ℤ} {J K U V : Selection p} {a : Layout p S n}
  {π ρ q s : Fin n → ℤ} {α β : Spin.Structure (Fin n)}
  {P : FamilyOut F (Fin n)} {b : Bool} {X Y : List (Fin n)}
  {B : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {M N C : Matrix (Fin n) (Fin n) F} {H : Form F (Fin n → F)}
variable [DecidableEq F]
variable {κ : Archive F (Fin n)}


open NR15.Labels NR15.Height
variable {f d : Ext F (Fin n → F) →ₗ[F] F}
open NR53.Front NR53.Skew.Hubs NR53.Phys NR53.Phys.Reader NR53.Branched.Restart
variable {τ : Reprice.Task (Ordinary.Name p S) n} {k o : ℕ} {R : Refill.File F}
  {Y₀ : Tableau F} {t : Replace.Packet F}

open NR53.Repair.Actual

def Untouched (root : Fin n → Fin n) (Y : Tableau F) (k : ℕ)
    (t : Replace.Packet F) (N : Matrix (Fin n) (Fin n) F) (U : Set (Fin n)) :=
  ∃ (R : Refill.File F) (g : Ext F (Fin n → F) →ₗ[F] F),
    R.table = Y ∧ R.tape = t ∧ R.rows = k ∧
    (∀ i, R.root i.val = (root i).val) ∧
    ∀ o < t.1, Disjoint (Old.area n t o) U →
      HasIsle R root (readable n Y) g o ∧ ∀ a b, Within (Old.area n t o) a →
      Within (Old.area n t o) b → g (gen F a * gen F b) = 0 →
      a ⬝ᵥ readable n Y *ᵥ b = a ⬝ᵥ N *ᵥ b

theorem unseen (a₀ : Archived (layout τ) α q Y₀ b t)
    (u : Flip.Encodes Y₀.1 (readable n Y₀) (rowBits n k))
    (before : NR53.Feasible A (markedCost c J) L J S)
    (z : Root.NoNeutral A (markedCost c J) L J S)
    (post : NR53.Feasible A (markedCost c K) L K T)
    (uniq : Root.NoNeutral A (markedCost c K) L K T)
    (v : BaseForm A J S (layout τ) (readable n Y₀))
    (l : Tight A (markedCost c J) L J S K T)
    (r : Rates (layout τ) J (markedCost c J) L (leafFees n Y₀))
    (y : Principal ((layout τ).used (J ∆ K) T).reverse (readable n Y₀) N) :
    Untouched (Recording.label τ) Y₀ k t N ((layout τ).domain (J ∆ K) T) := by
  obtain ⟨β,P,B,H,al,pairs,count,run,legal,blank,rep⟩ := route a₀ u
  have d₀ := run.kept.taped.built
  obtain ⟨X,e,p,f,d,h,o⟩ := focus before z post uniq v l r y al d₀ legal rep
    (fun i m => (a₀.other _ (a₀.sites.separate T i m)).symm)
  let R := replay τ k Y₀ t
  have label (i) : R.root i.val = (Recording.label τ i).val := by
    simp [R,replay,Refill.File.root]
  refine ⟨R,d-f,rfl,rfl,rfl,label,?_⟩
  intro k' k₀ miss
  have w : ∀ i ∈ Old.area n t k', i ∉ X++(layout τ).cuts T := by
    intro i g m
    exact Set.disjoint_left.mp miss g ((e.append_right _).mem_iff.mp m)
  refine ⟨?_,fun _ _ a b => h.agrees a b w⟩
  apply travel run (Reader.binary τ) label (pair_labels pairs) (pair_even pairs r)
    (fun _ _ => rfl) (fun _ _ => rfl) (by intro i h; omega) _ p o (Refill.odd _ _)
    (Nat.zero_le _) (by omega) (fun i h t => w i t (List.mem_append.mpr (.inl h)))
  rw [← rep]
  exact FitsInside.surface d₀ blank

end NR15.Lith
