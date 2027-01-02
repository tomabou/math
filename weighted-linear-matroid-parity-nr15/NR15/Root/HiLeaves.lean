import NR15.Root.HiRoute
import NR15.Cedar.Strict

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

open NR15.Laurel
variable {R : Request F} {ν : Reprice.Task (Ordinary.Name p S) m}

local notation "depthZ" => Prod.snd (Prod.fst (Prod.fst (Prod.fst (Prod.fst z))))
local notation "identity" => Function.Embedding.refl (Fin n)

open NR53.Phase
variable {B : Matrix (Fin n) (Fin n) F}

variable [NeZero n]


def office (r p : ℕ) (z : Depot F) (v : Addr) (l u : Ordinary.Answer) (x : Tableau F) :=
  rejoin (along (sheet r p z v l u x))

theorem office_eq (e : z.1.1.1.1.1 = n) :
    (office r p z v l u x).1.tape = (ready n r p z v l u x).tape ∧
    (office r p z v l u x).1.table = (ready n r p z v l u x).table ∧
    (office r p z v l u x).1.rows = (ready n r p z v l u x).rows := by
  rw [office,Restart.rejoin,Restart.along]
  dsimp only
  rw [refolded_eq,sent_eq,e]
  exact ⟨rfl,rfl,rfl⟩

namespace Source
variable (d₁ : Source A w L J S l u z x v τ B s α)
  (a₀ : Branched.Full A w L J S l (z,x,v) d₀)
  (c₀ : Masks u J S) (e₀ : Tight A w L J S J S)
local notation "o₁" => office r p z v l u x
local notation "Y" => Prod.fst o₁
include d₁

theorem dimensions :
    (Refill.File.width Y) = n ∧ (Refill.File.rows Y) = z.1.1.1.1.2 := by
  obtain ⟨_,a,b⟩ := office_eq (x:=x) (v:=v) (l:=l) (u:=u) (r:=r) (p:=p) d₁.filed.length
  exact ⟨(congrArg (fun t => t.1.1) a).trans d₁.align.size,b.trans d₁.align.high⟩

include a₀ c₀ e₀
theorem catalog :
    Catalog n (Branched.start (convert o₁).1 0) (Refill.File.tape Y) := by
  have b := refold (U:=copy (sent (sheet r p z v l u x))) (s:=clips (sheet r p z v l u x))
    (certify a₀ c₀ e₀)
  change Certified (Refill.File.width Y) Y at b
  rw [d₁.dimensions.1] at b
  exact ⟨b.legal.valid b.sorted,fun i => (Cedar.played (x:=Y) d₁.dimensions.1 i).symm⟩

theorem keep (G : Guide n f (initialArchive z) x o)
    (w₀ : Cedar.Legal n f)
    (h : ∀ i : Fin n, count (initialArchive z) i (initialArchive z).1 ≤ count f i f.1 + o) :
    Change n f (Refill.File.tape Y) (o+1) := by
  have t := (office_eq (x:=x) (v:=v) (l:=l) (u:=u) (r:=r) (p:=p) d₁.filed.length).1
  have r := (d₁.catalog a₀ c₀ e₀).marked
  rw [t] at r ⊢
  exact d₁.change c₀ e₀ G w₀ r h

end Source
end Logbook
end NR15.Root.High
