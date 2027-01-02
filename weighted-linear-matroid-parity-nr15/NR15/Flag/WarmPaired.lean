import NR15.Flag.WarmWharf
import NR15.Flag.WarmAligned
import NR15.Flag.WarmTag
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Aux
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree NR15.Flag.Ordered
open NR15.Root NR53.Phys.Bands
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {p s : Fin N → ℤ} {h : Fin N → Pile F}
  {U H : Type} {D : Skew.Family F (Fin N) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin N)}
  {L : Type} [DecidableEq L]
  {z : Layer R p s h P} {q : z.Tops → Tagged F (Fin N) L}
  {k : H} {T : Set H} {i j : Fin N}
  {K : Type} {τ : Reprice.Task K N}
  {A : Matrix (Fin N) (Fin N) F} {f : L → K} {pay : L → ℤ}
  {Y : Publication F N L}
  {x : Cabinet F} {g : ℕ}

variable {M : ℕ} {σ : Fin N → Fin M}
  {p' s' : Fin M → ℤ} {h' : Fin M → Pile F}
  {U' H' : Type} {D' : Skew.Family F (Fin M) U'} {R' : Hubs D' H'}
  {P' : H' → FamilyOut F (Fin M)}
  {L' : Type} [DecidableEq L']
  {z' : Layer R' p' s' h' P'} {q' : z'.Tops → Tagged F (Fin M) L'}
  {k' : H'} {T' : Set H'} {i' j' : Fin M}
  {K' : Type} {τ' : Reprice.Task K' M}
  {A' : Matrix (Fin M) (Fin M) F} {f' : L' → K'} {pay' : L' → ℤ}
  {Y' : Publication F M L'}
  {y : Cabinet F} {g' : ℕ}

open NR15.Flag.Ordered.TF
variable [Fintype L] [Fintype L'] [DecidableEq F]
    {d : ↥(NR15.Flag.Ordered.TF.Children z k) → Ledger F N L}
    {d' : ↥(NR15.Flag.Ordered.TF.Children z' k') → Ledger F M L'}
    {e : Cells d ≃ Cells d'}



variable [Fintype U] [Fintype U']

variable (r : Scene x A τ f pay Y g T z q k d)
    (r' : Scene y A' τ' f' pay' Y' g' T' z' q' k' d')

    {I : ChildrenAt z k ≃ ChildrenAt z' k'}
    {u : ChildrenAt z k}
    (a₀ : Relation z k z' k' σ I)




open Wharf
variable {v : ChildrenAt z k → ℕ} {v' : ChildrenAt z' k' → ℕ}
    {w w' : Wharf.Form F} {o o' n : ℕ} {A₀ A₁ : TagTree.Array}
    {tag : L → ℕ} {tag' : L' → ℕ}
    {K₀ : ChildrenAt z k → ℕ} {K₁ : ChildrenAt z' k' → ℕ}
    (z₀ : Spec w d v u o) (z₁ : Spec w' d' v' (I u) o')
    (a : ∀ i, Bundle.Resides (d i) (Bottom.prior w.1 (v i)) tag A₀ n (K₀ i))
    (a' : ∀ i, Bundle.Resides (d' i) (Bottom.prior w'.1 (v' i)) tag' A₁ n (K₁ i))
    (all : ∀ i, packet w' (v' (I i)) = packet w (v i))
    (hubs : ∀ i, hub w'.2 (v' (I i)) = hub w.2 (v i))
    (starts : n = beginAt w.2) (starts' : n = beginAt w'.2)
    (same : ∀ i, Cloned σ (d i) (d' (I i)))


include a a' all

theorem mapped_address (i : ChildrenAt z k) (j : Fin (d i).n) (l : Fin (d' (I i)).n)
    (h : j.val = l.val) :
    addr w' d' v' ⟨I i,some l⟩ = addr w d v ⟨i,some j⟩ := by
  rw [← get_arm (u:=w') (l:=I i) a' l,← get_arm (u:=w) (l:=i) a j,all,h]

include same hubs in
theorem mapped_addresses (i : Cells d) :
    addr w' d' v' (reindex same i) = addr w d v i := by
  rcases i with ⟨j,_|l⟩
  · exact hubs _
  exact mapped_address a a' all j l (finCongr (same j).width l) rfl

include z₀ z₁ starts starts'
theorem paired_labels (i : ChildrenAt z k) (h : TagTree.Agrees A₀ A₁ n) :
    Agreed tag tag' (d i) (d' (I i)) := by
  have b := z₀.stores a starts.le i
  have c := z₁.stores a' starts'.le (I i)
  rw [all] at c
  rw [← starts] at b
  exact agreed rfl (b.grow h le_rfl le_rfl) c

include r r' a₀ in
theorem paired_columns (i : ChildrenAt z k)
    {W : Fin (d i).n → Fin N → F} {W' : Fin (d' (I i)).n → Fin M → F}
    (h : Under x (g+1) (childAt z k i) s (d i) W)
    (h' : Under y (g'+1) (childAt z' k' (I i)) s' (d' (I i)) W')
    (e : ∀ (j : Fin (d i).n) (l : Fin (d' (I i)).n), j.val = l.val → W' l = send F σ (W j)) :
    Cloned σ (d i) (d' (I i)) := by
  have b := z₀.stores a starts.le i
  have c := z₁.stores a' starts'.le (I i)
  rw [all] at c
  exact aligned_rows r r' a₀ h h' b.toStores c.toStores rfl (fun _ _ => rfl) e

end NR15.Flag.Aux
