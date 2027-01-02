import NR15.Flag.SightVisible

/-! Advance the logical basis by replaying the last card of
each physical location touched during this pass. -/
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

def rise (e : Fin L ≃ Fold.Bucket b₀ ℓ) (ψ : BasisAt F N)
    (ξ' : Fold.Slot x → BasisAt F N) : BasisAt F N :=
  fun i => if h : ∃ j, i ∈ Body b₀ (e j).val then ξ' (e (latest h).choose).val i else ψ i

theorem idle (h : ¬∃ j, i ∈ Body b₀ (e j).val) :
    rise e ψ ξ' i = ψ i := dif_neg h

theorem recent (q : Latest e i₀ i) : rise e ψ ξ' i = ξ' (e i₀).val i := by
  have h := show ∃ j, i ∈ Body b₀ (e j).val from ⟨i₀,q.1⟩
  have g := (latest h).choose_spec
  have l : (latest h).choose = i₀ := Fin.ext (le_antisymm
    (le_of_not_gt (fun k => q.2 _ k g.1)) (le_of_not_gt (fun k => g.2 _ k q.1)))
  unfold rise
  rw [dif_pos h,l]

theorem completed (e : Fin L ≃ Fold.Bucket b₀ ℓ) (h : lev b₀ a < ℓ+1) :
    entered e L a := by
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with w|w
  · exact .inl w
  obtain ⟨i,g⟩ := e.surjective ⟨a,w⟩
  exact .inr ⟨i,i.isLt,congrArg Subtype.val g⟩

include z₀ in
theorem next (mov : Moving b₀ ℓ ξ ψ) (x₀ : Extends e 0 G ξ γ G' ξ' γ') :
    Moving b₀ (ℓ+1) ξ' (rise e ψ ξ') := by
  constructor
  · intro i g
    rw [idle (fun ⟨j,h⟩ => g ⟨_,(e j).property.trans_lt (Nat.lt_succ_self _),h⟩)]
    exact mov.idle _ (fun ⟨a,l,m⟩ => g ⟨a,l.trans (Nat.lt_succ_self _),m⟩)
  intro i a l m best
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp l) with w|w
  · have g : ¬∃ j, i ∈ Body b₀ (e j).val := by
      rintro ⟨j,h⟩
      exact (lower (w.trans_eq (e j).property.symm) h m).not_ge
        (best _ ((e j).property.trans_lt (Nat.lt_succ_self _)) h)
    rw [idle g,← (x₀.prior a (.inl w)).2.1]
    exact mov.atTop _ _ w m (fun b p q => best _ (p.trans (Nat.lt_succ_self _)) q)
  obtain ⟨j,g⟩ := e.surjective ⟨a,w⟩
  have p : (e j).val = a := congrArg Subtype.val g
  subst a
  exact recent (i₀:=j) ⟨m,fun k h v => (ahead z₀ m v h).not_ge
    (best _ ((e k).property.trans_lt (Nat.lt_succ_self _)) v)⟩

end Sight
end Pass
end Bottom
end NR15.Flag.Ordered
