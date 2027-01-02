import NR15.Flag.VaultWide

/-! A binary terminal component uses its surviving axis
directly and carries one input label. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered
open NR53 NR53.Phys NR53.Phys.Drain NR53.Wedge NR53.Wedge.Recover
open NR53.Front Finset Matrix Module NR53.Skew NR53.Skew.Hubs
open NR15.Root.Tags NR15.Tier.Tree
open scoped Classical
variable {F : Type} [Field F] {N : ℕ}
  {s : Fin N → ℤ} {m : ℕ}
open NR53.Phys.Bands
variable {x : Cabinet F} {g t : ℕ} {i j : Fin N}



open NR53.Packing NR15.Tier NR15.Run
variable [DecidableEq F] {M : Fold.Panel F} {y : Publication F N (Fin m)}
    {d : Ledger F N (Fin m)}



variable {a : Fold.Slot x} {b₀ : Level.Sound N x}
open NR15.Tier

variable {Z Z' : TagTree.Array} {n n' v v' : ℕ} {u : Card} {θ : d.Slot → Fin N}
    (light : Paint x s)
    (leaves : Identifies M Z m)
    (room : max N m ≤ n)

namespace Bottom

open NR15.Tier.Fold
namespace Pass
variable {L ℓ t₀ j₀ k₀ : ℕ} {e : Fin L ≃ Fold.Bucket b₀ ℓ}
    {i₀ j₁ : Fin L}
    {ξ ξ' : Fold.Slot x → BasisAt F N} {γ γ' : Fold.Slot x → TagAt N}
    {ψ : BasisAt F N} {P₀ : Bundle.Packet} {o₁ : Outlet F} {W : Mem Card}

variable {G G' : Archive F}
    (z₀ : Schedule b₀ M ℓ e)
    (run : Running b₀ M e y s n G ξ γ ψ t)
    (ext : Extends e t G ξ γ G' ξ' γ')


variable {u₁ : Bool}
open Bundle

variable {u₂ : Bool} {φ : ℕ → Dual F (Fin N → F)}
    {Y Y' : Mem F}

namespace Vault
open Sight Course
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    {δ : ℝ} (pos : 0 < δ) {z z' : Course.State F}
local notation "x₁" => ((M,N,Level.count x,m) : Task F)

variable (done : Course.Finished r.sound M y s (Course.count N) z ξ γ ψ)
local notation "q₁" => ((M,z) : Shelf F)

theorem root_wage (x : Cabinet F) (j : Fin N) :
    wageOn N x 0 j = x.1.1.1.2 j.val := by
  simp only [wageOn,Slice.wage,Slice.initial,Slice.pileAt,Pile.slice_zero,Pile.cash]
  ring

include r done
theorem binary_data (w : ¬Wide x i) (m : j ∈ Level.cell x 0 i) (v : j ≠ i) :
    data (q₁) j.val = (1,wageOn N x 0 j,Fold.Panel.serial M i.val) := by
  change note M (Vault.index (q₁)) j.val = _
  rw [note,axis_name r,m.2,ite_eq_right (mt Fin.ext v),blank r done m w,
    raw_wage r,root_wage]
  rfl

include light
theorem binary (w : ¬Wide x i) (u : Dyad M x s 0 i d) (q : AtCell x y s 0 i d) :
    ∃ θ, Registered x y s M z ψ i d θ := by
  obtain ⟨j,l,_,b,v,g,rfl⟩ := u
  have f := binary_data r done w v g
  rw [b] at f
  refine ⟨extra i (fun _ => j),q,rfl,?_,?_,fun _ => light j,?_,?_,?_,?_⟩
  · rintro (_|k)
    · exact q.resident
    exact v
  · rintro (_|k) (_|l) e
    · rfl
    · exact (g (Eq.symm e)).elim
    · exact (g e).elim
    exact congrArg some (Subsingleton.elim (α:=Fin 1) k l)
  · rintro (_|k)
    · exact from_small r done q.resident w
    exact from_small r done v w
  · intro k
    change (data (q₁) j.val).1 = 1 - (k : Fin 1).val
    rw [f,show (k : Fin 1).val = 0 from Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ k.isLt)]
  · intro k
    exact congrArg (fun a : Entry => a.2.1) f
  intro k
  change NR15.Root.DNS.Stack.Lists (tags (q₁) (visits N (Level.count x)) j.val)
    (({l} : Finset _).image Fin.val)
  rw [tags,f,Finset.image_singleton]
  have h : TagTree.Valid z.2.1.1.2 z.1 l.val {l.val} 2 :=
    TagTree.Valid.leaf (done.leaves _ l.isLt)
      (l.isLt.trans_le ((le_max_right _ _).trans done.room))
  exact h.read (Nat.le_add_right _ _)

end Vault
end Pass
end Bottom
end NR15.Flag.Ordered
