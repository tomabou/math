import NR15.Root.HiClean
import NR15.Root.HiFair
import NR15.Root.HiWick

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
variable {o₀ : ℕ} {X : Tableau F} {I : Set ℕ}

structure Guide (n : ℕ) (f g : Replace.Packet F) (x : Tableau F) (d : ℕ) : Prop where
  shadow : Shadow n f g d
  thick : Thick n f
  distinct : Distinct n f
  canon : ∀ [NeZero n], ∃ y : Refill.File F, y.tape = f ∧ Vote.Rated y n ∧
    (∀ k < f.1, Narrow y n k) ∧
    (∀ i : Fin n, d+1 < count f i f.1 → y.table.2 i.val = x.2 i.val)

theorem old_legal (h₀ : Branched.Full A w L J S l (z,x,v) d₀)
    (t₀ : z.1.1.1.1.1 = n) : Marked n (initialArchive z) (initialArchive z).1 :=
  (original h₀ t₀).valid (collected (z:=unroll z) t₀)

namespace Guide
variable (G : Guide n f g x o)
include G

theorem erased (t₀ : Reduce.Peel.Trace n g t) (y₀ : Cedar.Legal n t) :
    Shadow n f t (o+1) :=
  G.shadow.erase G.thick G.distinct t₀ (y₀.valid (Sorted.trim G.shadow.new.sorted t₀))

theorem initial [NeZero n] (r₀ : Cedar.Legal n f) (b₀ : Archived a α q x θ g)
    (e₀ : X = (Reduce.Peel.clean n x g).1)
    (t₀ : Reduce.Peel.Trace n g t) (y₀ : Cedar.Legal n t) :
    Initial (proxy X t) n (Used n f t (o+1)) := by
  obtain ⟨y,h,r,u,w⟩ := G.canon
  have p (i : Fin n) (q : o + 1 < count f i f.1) :
      y.table.2 i.val = X.2 i.val := by
    rw [e₀,price b₀ (fun _ y => G.shadow.no_tiny G.thick q y)]
    exact w _ q
  subst f
  exact Shadow.fair (z:=y) (z':=proxy X t) r₀ y₀ (G.erased t₀ y₀) p r u

end Guide
end Logbook
end NR15.Root.High
