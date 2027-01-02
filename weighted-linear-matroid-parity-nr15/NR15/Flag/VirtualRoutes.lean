import NR15.Flag.VirtualStamp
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

abbrev Routes := Notes × Mem ℕ × Mem ℕ

def extra (a : Notes) := tab 0 a.1.1 (fun i => add a (a.1.2 i))
def number (z : Shelf F) (a : Notes) := tab 0 (z.old.1+1) (old z a)
def routes (z : Shelf F) (r : ℕ) : Routes :=
  let a := noted z r
  (a,number z a,extra a)

def picked (b : Routes) (i : ℕ) := b.1.1.2 i
def alive (b : Routes) (i : ℕ) := 0 < (b.1.2 (picked b i)).2
instance (b : Routes) (i : ℕ) : Decidable (alive b i) := by unfold alive; infer_instance

def amount (z : Shelf F) (b : Routes) := b.2.1 z.old.1

structure Numbered (z : Shelf F) (r : ℕ) (Γ : V → Spin.Structure (Fin n))
    (jv : V → Fin n) (e : Fin (roster z).1 ≃ V) : Prop where
  valid : Valid Γ (roster z) jv z
  label : ∀ i, (roster z).2 i.val = code jv (e i)

namespace Numbered
variable {e : Fin (roster z).1 ≃ V} (u : Numbered z r Γ jv e)
include u
local notation "price" => q₀ z.old r
local notation "toll" => bead (price) jv
local notation "doors" => gate z.old r jv
local notation "order₀" => Queue.post (toll) (doors)
local notation "order₁" => Queue.inset (toll) (doors) (code jv)
local notation "plan" => routes z r

theorem top_entry (a : k ≤ z.old.1) :
    (plan).2.1 k = order₀ k := by
  change number z (noted z r) k = _
  rw [number,tab_in _ _ (by omega : k < z.old.1+1)]
  exact u.valid.old _ _

theorem count : amount z (plan) = order₀ z.old.1 := u.top_entry le_rfl
theorem ceiling : amount z (plan) ≤ z.old.1 + (roster z).1 := by
  rw [u.count,← u.valid.old]
  exact u.valid.size _

theorem branch (i : Fin (roster z).1) :
    (plan).2.2 i.val = order₁ (e i) := by
  change extra (noted z r) i.val = _
  rw [extra,tab_in _ _ (show i.val < (noted z r).1.1 from i.isLt)]
  change add (noted z r) ((roster z).2 i.val) = _
  rw [u.label]
  exact u.valid.add _ _

theorem token (i : Fin (roster z).1) :
    alive (plan) i.val ↔ 0 < toll (e i) := by
  unfold alive
  change 0 < ((noted z r).2 ((roster z).2 i.val)).2 ↔ _
  rw [u.label i,u.valid.slot]
  simp only [bead]
  split <;> omega

theorem top_lt (a : k < z.old.1) : (plan).2.1 k < amount z (plan) := by
  rw [u.top_entry a.le,u.count]
  exact Queue.growing _ _ a

theorem branch_lt (i : Fin (roster z).1) (h : alive (plan) i.val) :
    (plan).2.2 i.val < amount z (plan) := by
  rw [u.branch,u.count]
  exact Queue.previous (first z.old r jv (e i)).1 ((u.token _).mp h)

theorem order {l : ℕ} (a : k < l) (b₀ : l ≤ z.old.1) :
    (plan).2.1 k < (plan).2.1 l := by
  rw [u.top_entry b₀,u.top_entry (a.le.trans b₀)]
  exact Queue.growing _ _ a

theorem apart (a : k < z.old.1) (i : Fin (roster z).1) (h : alive (plan) i.val) :
    (plan).2.1 k ≠ (plan).2.2 i.val := by
  rw [u.top_entry a.le,u.branch]
  exact Queue.split_slots ((u.token i).mp h)

theorem inj (d : Function.Injective (code jv)) (i j : Fin (roster z).1)
    (h₁ : alive (plan) i.val) (h₂ : alive (plan) j.val)
    (w : (plan).2.2 i.val = (plan).2.2 j.val) : i = j := by
  rw [u.branch,u.branch] at w
  exact e.injective (Queue.unique d ((u.token i).mp h₁) ((u.token j).mp h₂) w)

theorem complete (d : Function.Injective (code jv)) (a : k < amount z (plan)) :
    (∃ j < z.old.1, (plan).2.1 j = k) ∨
      ∃ i : Fin (roster z).1, alive (plan) i.val ∧ (plan).2.2 i.val = k := by
  rw [u.count] at a
  have x := mem_range.mpr a
  rw [← Queue.cover (k:=z.old.1) d (fun g => (first z.old r jv g).1)] at x
  rcases mem_union.mp x with p|p
  · obtain ⟨j,b,rfl⟩ := mem_image.mp p
    exact Or.inl ⟨j,mem_range.mp b,u.top_entry (mem_range.mp b).le⟩
  obtain ⟨g,b,rfl⟩ := mem_image.mp p
  obtain ⟨i,rfl⟩ := e.surjective g
  exact Or.inr ⟨i,(u.token _).mpr (mem_filter.mp b).2,u.branch _⟩
end Numbered
end Registry

end NR53.Wedge.Spin.Deferred.Nested.Cut.ReserveSplit

