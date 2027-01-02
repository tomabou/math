import NR15.Flag.VirtualCollapse
import NR15.Root.MdReveal
import NR15.Flag.VirtualConnect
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



open NR15.Root.Slice
variable [NeZero n]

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

theorem original_step (a : k < z.old.1) :
    NR15.Reel.step n (out) (order₀ k) = NR15.Reel.step n z.old k := by
  obtain ⟨t,d⟩ := u.copied a
  have b : (out).2.2 (order₀ k) = z.old.2.2 k := congrArg Prod.snd d
  have m : (out).2.1.2 (order₀ k) = z.old.2.1.2 k := congrArg Prod.fst d
  have c : (orderTag n (out)).col (order₀ k) = (orderTag n z.old).col k := by
    funext i
    rw [read_col t,read_col a,b]
  have j : Old.pin n (out) (order₀ k) = Old.pin n z.old k := by
    unfold Old.pin
    simp only [m]
  unfold NR15.Reel.step Old.delta
  rw [c,j]

theorem fake_step (m : Function.Injective (code jv)) (a : 0 < toll g) :
    NR15.Reel.step n (out) (order₁ g) = 1 := by
  obtain ⟨t,d⟩ := u.added m a
  have b : (out).2.2 (order₁ g) = raw (code jv g) := congrArg Prod.snd d
  have s : ((out).2.1.2 (order₁ g)).1 = (jv g).val := congrArg (fun z => z.1.1) d
  have j : Old.pin n (out) (order₁ g) = jv g := by
    simp [Old.pin,s]
  have c : (orderTag n (out)).col (order₁ g) = axis F (jv g) := by
    funext i
    rw [read_col t,b]
    exact raw_at _ _
  have y : Old.delta n (out) (order₁ g) = 0 := by
    funext i
    rw [Old.delta,c,j]
    change Wedge.offset (jv g) (axis F (jv g)) i = 0
    rw [Wedge.offset]
    by_cases h : i = jv g
    · subst i;simp
    simp [axis,h,Ne.symm h]
  ext i l
  simp [NR15.Reel.step,NR53.Repair.changeAt,y]

theorem same_low (m : Function.Injective (code jv)) (h : z.width = z.old.2.1.1)
    (b : Mem Bool) (N H a : ℕ) (L : Matrix (Fin n) (Fin n) F) :
    lowTable (out) b N H a L = lowTable z.old b N H a L := by
  unfold lowTable NR15.Root.Slice.through
  congr 2
  refine (u.stamped h m).order.collapse ?_ ?_ ?_
  · intro i y
    rw [u.top_entry y.le]
    exact u.original_step y
  · intro i y
    simp only [heavy,u.top_entry y.le,u.old_area y]
  intro j p q
  rcases u.complete m p with ⟨i,y,f⟩|⟨i,y,rfl⟩
  · exact (q i y f).elim
  rw [u.branch]
  exact u.fake_step m ((u.token i).mp y)

end Numbered
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

