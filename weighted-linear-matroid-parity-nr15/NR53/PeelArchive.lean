import NR53.PeelTraverse
import NR53.PeelBase

/-! Transfer the two-axis basis change to the sparse physical board and keep the end-to-end basis tests and weight identities. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched
open Finset Matrix Skew Skew.Hubs Wedge Front
variable {F : Type} [Field F] {r p h n : ℕ} {A : Mat F r p} {J K : Selection p}
  {S T : Selection r} {w : Fin p → ℤ} {L L' : Prices r h}
  {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {P : H → FamilyOut F (Fin n)} {f : Fin n → Prop} {m : Fin n → Fin n}
  {d : Mem ℕ} {g : ↥S → Fin n} {i j : ↥S} {M : ℕ}
variable [DecidableEq F] {z : Depot F} {live : Mem Bool}
open Phys
variable {τ : Reprice.Task (Ordinary.Name p S) n}
  {C : Matrix (Fin n) (Fin n) F} {s : Fin n → ℤ}
open scoped symmDiff
variable {V Y : Selection p} {Z : Selection r} {x : Fin n}
variable {a : Layout p S n} {π : Fin n → ℤ}
open Ordinary
variable {v : Addr} {l u : Answer} {o : Switch}
open Phase
variable {d : ℕ} {side : Fin n → Bool}
variable {x : Tableau F} {α : Spin.Structure (Fin n)} {q : Fin n → ℤ}
  {B : Matrix (Fin n) (Fin n) F}
open Reader
local notation "rc" => (Sum.inl : Fin p → Name p S)
variable {m₀ : Bool} {t : Replace.Packet F} {y : Revision F}
  {P₀ : FamilyOut F (Fin n)} {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {H₀ : Form F (Fin n → F)}
open Spin.Fold
variable {xs : List (Slip F (Fin n))} {β : Spin.Structure (Fin n)}
  {B₀ E₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
open Reduce.Peel
variable {mp : Mem (ℕ × F × F)} {z₀ : Reduce.Peel.State F}

theorem Holds.peeled (h : Holds A w L J S a d v l x) (tw : Twin a (shades n x))
    (u : Aligned a α)
    (g : Ledger xs α (fun i => x.2 i.val) q (shades n x) P₀ A₀)
    (m : Ledger (broad xs) β (posted xs (fun i => x.2 i.val)) q (shades n x) P₀ B₀)
    (t : PairProduct (twos xs) E₀) (e : A₀ = E₀.trans B₀)
    (y : Spin.physical (Spin.forestForm H₀ A₀) = readable n x)
    (k : Gathers a.peer xs (fun i => x.2 i.val) z₀) :
    Holds A w L J S a d v l (Reduce.Peel.send x.1 z₀).1 ∧
      Spin.physical (Spin.forestForm H₀ B₀) = readable n (Reduce.Peel.send x.1 z₀).1 := by
  obtain ⟨C,side,b,f,r⟩ := h.form
  rw [same_board f] at y
  subst C
  have w₀ : Twin a (signs side) := by
    rw [← show (fun i : Fin n => x.1.2.1 i.val) = side from funext f.color]
    exact tw
  have j := b.remove_pairs u g m t e
  have r₀ := Layout.same_side w₀
  have c := t.expansion (Layout.peers g u) f.graded r₀
  have j₀ : cutMatrix (twos xs) (Spin.physical (Spin.forestForm H₀ A₀)) =
      Spin.physical (Spin.forestForm H₀ B₀) := by
    rw [e]
    exact t.cuts (B₀.trans (Spin.pairing H₀))
  have j₁ := k.2.1.result f (c.trans j₀) j.alt r₀
  refine ⟨⟨h.names,h.mask,⟨_,_,j,j₁,r⟩,?_⟩,(same_board (x:=(Reduce.Peel.send x.1 z₀).1) j₁).symm⟩
  change Rates a J w L (fun i => z₀.2.2 i.val)
  rw [funext k.2.2]
  exact h.cost.remove_pairs u g

/-! Erase all positive records on one real pair, with the original field, layout, prices at the root, masks, and row count. Keep a provenance witness. -/
def Reduce.Peel.Trace (n : ℕ) (t t' : Replace.Packet F) :=
  ∃ xs, Reduce.Stack n t xs ∧ Reduce.Stack n t' (broad (fold xs))

def Reduced (A : Mat F r p) (w : Fin p → ℤ) (L : Prices r h) (J : Selection p)
    (S : Selection r) (a : Layout p S n) (d : ℕ) (v : Addr) (l : Answer)
    (q : Fin n → ℤ) (t : Replace.Packet F) (z : Tableau F × Replace.Packet F) :=
  Holds A w L J S a d v l z.1 ∧ (∃ β, Archived a β q z.1 false z.2) ∧
    Wide n z.2 ∧ Reduce.Peel.Trace n t z.2 ∧ z.2.1 ≤ t.1

theorem Archived.peeled (m : Archived a α q x m₀ t) (h : Holds A w L J S a d v l x)
    (tw : Twin a (shades n x)) :
    Reduced A w L J S a d v l q t (Reduce.Peel.clean n x t) := by
  obtain ⟨P₀,A₀,H₀,c,g,f,r⟩ := m.stored
  obtain ⟨xs,b,_,u,β,Q₀,k,z,_⟩ := Spin.Fold.forest c (sign_odd _)
  obtain ⟨γ,B,E,e,y,p₀,r₀⟩ := k.strip (sign_odd _)
  have a₀ := z.trans e
  have u₀ : Aligned a β := ⟨z.zone.trans m.sites.zone,fun V => z.edge (m.sites.closed V)⟩
  have j := Reduce.stack u (m.length.trans b.symm)
  have v₀ := Reduce.Peel.gather (π:=fun i => x.2 i.val) j (Layout.peers k u₀) (p₀:=x.2) (fun _ => rfl)
  obtain ⟨h₀,b₀⟩ := h.peeled tw u₀ k y p₀ r₀ r v₀
  refine ⟨h₀,⟨γ,⟨a₀.zone.trans m.sites.zone,fun V => a₀.edge (m.sites.closed V)⟩,
    a₀.flat m.uniform,?_,v₀.1.1.trans y.length,Q₀,B,H₀,?_,g,
    fun i k d => f i k (a₀.cross d),b₀⟩,Reduce.Peel.wide v₀.1,
      ⟨xs,⟨m.length.trans b.symm,u⟩,v₀.1⟩,size_clean _ _ _⟩
  · rw [e.zone]
    intro i hi
    refine Eq.trans (m.other i (by rwa [← z.zone])) (Eq.trans ?_ (v₀.2.2 i).symm)
    rw [posted,no_change k.under hi,add_zero]
  · have l₀ := y.kept v₀.1.2
    rw [← funext v₀.2.2] at l₀
    exact l₀

end NR53.Branched
