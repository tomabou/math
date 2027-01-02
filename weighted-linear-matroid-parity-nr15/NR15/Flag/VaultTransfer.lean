import NR15.Flag.VaultGeometry

/-! Directory intervals of distinct root slots are disjoint.
The scattered arm metadata survives every subsequent write. -/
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

include r done

theorem put_off (l : top a = 0 → i ∉ Body r.sound a) (Y : Index) :
    put (q₁) a.val Y i.val = Y i.val := by
  obtain ⟨d,θ,q,_⟩ := done.all a
  rw [put,top_at r a]
  split
  next v =>
    apply scatter_off
    intro k t u
    let j : Fin d.n := ⟨k,t.trans_eq q.stores.len⟩
    have w : i = θ (some j) := Fin.ext (u.trans (q.pos.exact_pos j))
    exact l v (w.symm ▸ in_body.mpr (q.pos.inside (some j)))
  rfl

theorem stay (l : t ≤ (Level.directory x).1)
    (h : ∀ b : Fold.Slot x, t ≤ b.val → top b = 0 → i ∉ Body r.sound b) :
    Vault.index (q₁) i.val = stream (q₁) t i.val := by
  rw [index,length r]
  suffices y : ∀ k, t ≤ k → k ≤ (Level.directory x).1 →
      stream (q₁) k i.val = stream (q₁) t i.val from y _ l le_rfl
  intro k g v
  induction g with
  | refl => rfl
  | @step j le ih =>
    exact (put_off (a:=⟨j,v⟩) r done (h _ le) _).trans (ih (Nat.le_of_succ_le v))

theorem blank (v : i ∈ Level.cell x 0 j) (h : ¬ Wide x j) :
    Vault.index (q₁) i.val = (0,0,0) :=
  stay r done (Nat.zero_le _) (fun _ _ _ => unvisited v h _)

theorem at_slot (v : i ∈ Body r.sound a) (h : top a = 0) :
    Vault.index (q₁) i.val = put (q₁) a.val (stream (q₁) a.val) i.val := by
  refine stay r done a.isLt ?_
  intro b g w t
  have f : a = b := same_slot v t (h.trans_le (Nat.zero_le _)) (w.trans_le (Nat.zero_le _))
  exact (show a.val < b.val from g).ne (congrArg Fin.val f)

end Vault
end Pass
end Bottom
end NR15.Flag.Ordered
