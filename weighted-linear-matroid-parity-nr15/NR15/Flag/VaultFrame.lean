import NR15.Flag.VaultTransfer

/-! Logical interpretation of a root packet, in the original
physical order. -/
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

open NR15.Root

structure Registered (x : Cabinet F) (y : Publication F N (Fin m)) (s : Fin N → ℤ)
    (M : Fold.Panel F) (z : Course.State F) (ψ : BasisAt F N)
    (i : Fin N) (d : Ledger F N (Fin m)) (θ : d.Slot → Fin N) : Prop where
  valid : AtCell x y s 0 i d
  pivot : θ none = i
  inside : ∀ l, θ l ∈ Level.cell x 0 i
  inj : Function.Injective θ
  color : ∀ l, d.tint l = TF.tone (decide ((θ (some l)).val < Level.count x))
  column : ∀ l, ψ (θ l) = Ledger.touch i d l
  order : ∀ l, (data (M,z) (θ (some l)).val).1 = d.n-l.val
  wage : ∀ l, (data (M,z) (θ (some l)).val).2.1 = d.price l
  labels : ∀ l, DNS.Stack.Lists
    (tags (M,z) (Course.visits N (Level.count x)) (θ (some l)).val)
    (((d.marks l).image Fin.val))

variable (h : Manifest x y s (top a) (hub r.sound a) d (card (M,z) a.val)
      z.2.1.1.2 z.1 (limit r.sound a) θ)
    (first : top a = 0)

include r done h first
theorem written (l : Fin d.n) :
    Vault.index (q₁) (θ (some l)).val = mark (card (q₁) a.val) l.val := by
  rw [at_slot r done (in_body.mpr (h.pos.inside _)) first,put,top_at r a,
    ite_eq_left first,← h.pos.exact_pos]
  refine scatter_on (l.isLt.trans_eq h.stores.len.symm) ?_
  intro k t u
  let b : Fin d.n := ⟨k,t.trans_eq h.stores.len⟩
  have e : l = b := Option.some.inj (h.pos.inj
    (Fin.ext ((h.pos.exact_pos l).symm.trans (u.trans (h.pos.exact_pos b)))))
  exact congrArg (fun j : Fin d.n => mark (card (q₁) a.val) j.val) e.symm

theorem recorded (l : Fin d.n) :
    data (q₁) (θ (some l)).val =
      (d.n-l.val,d.price l,Bundle.token (card (q₁) a.val).1 l.val) := by
  have y : boss M (θ (some l)).val = (hub r.sound a).val := by
    rw [axis_name r,← first]
    exact (h.pos.inside _).2
  have w : (θ (some l)).val ≠ (hub r.sound a).val := mt Fin.ext (h.pos.away l)
  rw [data]
  change note M _ _ = _
  rw [note,y,ite_eq_right w,written r done h first l,mark,h.stores.len,← h.stores.price]
  exact ite_eq_right (Nat.sub_ne_zero_of_lt l.isLt)

end Vault
end Pass
end Bottom
end NR15.Flag.Ordered
