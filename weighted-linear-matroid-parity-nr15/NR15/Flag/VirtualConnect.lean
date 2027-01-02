import NR15.Flag.VirtualIndices
import NR15.Flag.VirtualTape
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit
open NR53.Branched NR53.Repair NR53.Repair.Actual NR53.Wedge NR53.Wedge.Spin
open NR53.Wedge.Spin.Deferred NR53.Wedge.Spin.Deferred.Ledger
open NR53.Wedge.Spin.Deferred.Ledger.Columns NR15.Root.Weave
open Matrix Finset Skew Module
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n o k r t : ℕ} {b : Bool}
  {π π₁ p s : Fin n → ℤ} {ρ : Fin n → Fin n} {q : Fin n → ℕ}
  {α : Spin.Structure (Fin n)} {l : ℤ} {i j : Fin n}
  {c d : Upper (Fin n)} {κ : Archive F (Fin n)} {μ : Replace.Packet F}
  {Q : FamilyOut F (Fin n)} {A : Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)}
local notation "Op" => Ext F (Fin n → F) ≃ₗ[F] Ext F (Fin n → F)

open Queue
variable {V : Type} [Fintype V] [DecidableEq V]
  {Γ : V → Spin.Structure (Fin n)} {jv : V → Fin n} {door wt bot key : V → ℕ}
  {top : ℕ → ℕ} {time : V → ℤ} {g : V} {S : Finset V}
  {η : Archive F (Fin n)} {ν : Replace.Packet F}

variable {B : Base V n} {D : V → Act F n} {f : Fin n → Fin n}
local notation "emb" => Function.Embedding.refl (Fin n)

open Upper.Align NR15.Root.Mid NR15.Flag.Lobby NR53.Branched.Refill
variable {relation : Fin n → Fin n → Prop} {z : Shelf F} {fee : Mem ℤ}
    {χ : Fin n → Bool} {K : Form F (Fin n → F)}

open NR15.Flag.Glass NR53.Branched.UpperFile
namespace Registry
variable {a : Ids} {i₀ : ℕ}



open NR53.Repair.Actual.Forest
open NR53.Postorder.Split
def changeZ (z : Shelf F) (r : ℕ) :=
  rebind z (tape (routes z r) z) (fees z (noted z r))

def marks (z : Shelf F) (r : ℕ) (D : Table) :=
  Stretch.color z.old.1 D (routes z r).2.1

def slices (z : Shelf F) (r : ℕ) (D : Table) :=
  Stretch.divide (amount z (routes z r)) (marks z r D)

def slots (z : Shelf F) (r : ℕ) (D : Table) (p₀ : Mem ℕ) :=
  Stretch.indices z.width (slices z r D) (marks z r D) (routes z r).2.1 p₀

namespace Numbered
variable {e : Fin (roster z).1 ≃ V} (u : Numbered z r Γ jv e)
include u
local notation "price" => q₀ z.old r
local notation "toll" => bead (price) jv
local notation "doors" => gate z.old r jv
local notation "order₀" => Queue.post (toll) (doors)
local notation "order₁" => Queue.inset (toll) (doors) (code jv)
local notation "plan" => routes z r
local notation "out" => tape (plan) z

theorem stamped (h : z.width = z.old.2.1.1) (m : Function.Injective (code jv)) :
    Stretch.Stamped z.old (out) (plan).2.1 := by
  refine ⟨h,⟨fun i p => u.top_lt p,fun i j p q => u.order p q.le⟩,?_,?_⟩
  · intro i p
    rw [u.top_entry p.le]
    have y := (u.copied p).2
    exact ⟨congrArg (fun d => d.1.1) y,congrArg Prod.snd y⟩
  intro k p q j g₀
  rcases u.complete m p with ⟨i,a,b⟩|⟨i,y,rfl⟩
  · exact (q i a b).elim
  rw [u.branch] at g₀ ⊢
  have y₀ := (u.added m ((u.token i).mp y)).2
  have y₁ : ((out).2.1.2 (order₁ (e i))).1 = code jv (e i) := congrArg (fun d => d.1.1) y₀
  have y₂ : (out).2.2 (order₁ (e i)) = raw (code jv (e i)) := congrArg Prod.snd y₀
  rw [y₁] at g₀
  rw [y₂,raw,store_other _ _ g₀]

theorem connected {D : Table} {p₀ : Mem ℕ} (h : z.width = n) (m : Function.Injective (code jv))
    (g₀ : Splice.Sound n (z.old,D,p₀)) :
    Splice.Sound n ((changeZ z r).old,slices z r D,slots z r D p₀) ∧
    (slices z r D).1 ≤ D.1 + 2 * (roster z).1 := by
  have a := u.stamped (h.trans g₀.width.symm) m
  refine ⟨a.sound g₀,(a.short g₀).trans ?_⟩
  change D.1 + 2*(amount z (plan) - z.old.1) ≤ _
  have := u.ceiling
  omega
end Numbered
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

