import NR15.Flag.SightProfile

/-! The final physical scatter supplies the output address
of every nonpivot arm. -/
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

namespace Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable (p : Running r.sound M e₀ y s n G ξ γ ψ L)
include r sch p
local notation "B₁" => ((M,ℓ),G)

theorem card_size (j : Fin L) : Bundle.count (lastCard (B₁) j.val).1 ≤ N := by
  obtain ⟨_,d,P,θ,Z,g,_⟩ := p.past j j.isLt
  have a : d.n+1 ≤ N := g.size.trans_le (by simpa using card_le_univ (Body r.sound (e₀ j).val))
  exact g.frame.stores.len.trans_le ((Nat.le_succ d.n).trans a)

theorem write_free (j : Fin L) (h : i ∉ Body r.sound (e₀ j).val) :
    record (B₁) (j.val+1) i.val = record (B₁) j.val i.val := by
  obtain ⟨_,d,P,θ,Z,g,_⟩ := p.past j j.isLt
  have e : i.val ≠ rawPivot (M,ℓ) j.val :=
    fun v => h ((Fin.ext (v.trans (index r sch _))).symm ▸ home r.sound (e₀ j).val)
  rw [update,retouch]
  dsimp only
  rw [store_other _ _ e]
  apply scatter_off
  intro k l u
  let t : Fin d.n := ⟨k,l.trans_eq g.frame.stores.len⟩
  have v : i = θ (some t) := Fin.ext (u.trans (g.frame.pos.exact_pos t))
  exact h (v.symm ▸ in_body.mpr (g.frame.pos.inside (some t)))

theorem write_hit (j : Fin L) (h : i ∈ Body r.sound (e₀ j).val) :
    record (B₁) (j.val+1) i.val =
      if i = hub r.sound (e₀ j).val then 1 else γ (e₀ j).val i + 2 := by
  obtain ⟨_,d,P,θ,Z,g,v⟩ := p.past j j.isLt
  rw [update,retouch]
  dsimp only
  rw [index r sch]
  by_cases e : i = hub r.sound (e₀ j).val
  · rw [ite_eq_left e,e,store_same]
  rw [ite_eq_right e,store_other _ _ (mt Fin.ext e)]
  obtain ⟨k,w⟩ := occupied g h e
  have y := g.frame.pos.exact_pos k
  rw [← w,← y,v.2]
  refine scatter_on (k.isLt.trans_eq g.frame.stores.len.symm) ?_
  intro b a z
  let l : Fin d.n := ⟨b,a.trans_eq g.frame.stores.len⟩
  have m : k = l := Option.some.inj (g.frame.pos.inj
    (Fin.ext (y.symm.trans (z.trans (g.frame.pos.exact_pos l)))))
  exact congrArg (fun t : Fin d.n => Bundle.name (G.2 j.val).1.1.1 t.val + 2) m.symm

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
