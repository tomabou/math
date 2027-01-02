import NR15.Root.HiPost
import NR15.Cedar.Store

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.High
open NR53 Finset
open scoped Classical

namespace Logbook
open NR53 NR53.Front NR53.Phys NR53.Phys.Reader NR53.Phys.Reader.Collect NR53.Branched
open NR53.Branched.Refill NR53.Branched.Restart NR53.Wedge NR53.Repair.Actual Old NR15.Canopy
open NR53.Wedge.Spin NR15.Vote
open scoped Classical symmDiff
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p h : ℕ}
  {A : Mat F r p} {w : Fin p → ℤ} {J K : Selection p}
  {S T : Selection r} {L : Prices r h}
  {τ : Reprice.Task (Ordinary.Name p S) n}
  {i j k : Fin n} {x : Tableau F}
  {t : Replace.Packet F} {π s q : Fin n → ℤ}
  {P₀ : FamilyOut F (Fin n)}
  {A₀ : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
  {α : Spin.Structure (Fin n)}
  {l u : Ordinary.Answer} {v : Addr}
  {z : Depot F} {d₀ : Packing.IndexStack F} {a : Layout p S n}
  {c : Mem F} {e : Fin m ↪ Fin n}
  {y : Refill.File F} {pack : Package F}

open NR53.Wedge.Spin.Fold
variable {f g : Replace.Packet F} {θ : Bool}

open NR15.Cedar

theorem price (b₀ : Archived a α q x θ g)
    (h₀ : ∀ l < g.1, i ∈ Old.area n g l → ¬ Tiny (Old.area n g l)) :
    (Reduce.Peel.clean n x g).1.2 i.val = x.2 i.val := by
  obtain ⟨P₀,A₀,H₀,c,_⟩ := b₀.stored
  obtain ⟨xs,b,_,u,β,Q₀,k,z,_⟩ := Spin.Fold.forest c (sign_odd _)
  have a₀ : Aligned a β := ⟨z.zone.trans b₀.sites.zone,fun V => z.edge (b₀.sites.closed V)⟩
  have e := b₀.length.trans b.symm
  have j := Reduce.stack u e
  have v₀ := Reduce.Peel.gather (π:=fun i => x.2 i.val) j (Layout.peers k a₀)
    (p₀:=x.2) (fun _ => rfl)
  exact (v₀.2.2 i).trans (unposted u e h₀ _)

theorem lic (b₀ : Archived a α q x θ g) : Cedar.Legal n g := by
  obtain ⟨_,_,_,d,_⟩ := b₀.stored
  exact legal d b₀.length

theorem free (τ : Reprice.Task (Ordinary.Name p S) n)
    (ν : Reprice.Task (Ordinary.Name p S) m) : m = n := by
  have a := Fintype.card_congr τ.place
  have b := Fintype.card_congr ν.place
  simp only [Fintype.card_fin] at a b
  omega

theorem self {e : Fin n ↪ Fin n} (h : StrictMono e) :
    e = Function.Embedding.refl (Fin n) := by
  ext i
  exact congrArg Fin.val (show e i = i by
    refine le_antisymm ?_ (h.id_le i)
    simpa using ((Fin.rev_strictAnti.comp_strictMono h).comp Fin.rev_strictAnti).id_le (Fin.rev i))

end Logbook
end NR15.Root.High
