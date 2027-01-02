import NR15.Flag.PassReports

/-! The keys of terminal packets must still be readable at the
end of the level. No future stage can revive such a key, even if
a later slot starts a fresh chain at the next timestamp. -/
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


def Terminal (b₀ : Level.Sound N x) (a : Fold.Slot x) :=
  ∀ r, ¬Heavy b₀ r a

variable (done : Terminal b₀ (e i₀).val)
    (used : Arm b₀ (e i₀).val i u₁)

include run used
theorem old_wire (b : i₀.val < t) :
    γ (e i₀).val i < address N n (i₀.val+1) := by
  obtain ⟨_,d,P,θ,Z,h,f⟩ := run.past _ b
  rw [address_step]
  exact retained_bound h f used

include z₀ done
theorem dormant (j : ℕ) (b : j < t) (p : i₀.val < j) :
    ¬Script.marked (actions G u₁ j) (γ (e i₀).val i) := by
  have w := old_wire run used (p.trans b)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro h
    obtain ⟨P,f,g⟩ := step_data run j b
    obtain ⟨k,m⟩ := mem_pool.mp ((f u₁).before _ h)
    obtain ⟨a,r,l⟩ := g.old _ _ u₁ m (w.trans_le (address_mono p))
    obtain ⟨s,v,y⟩ := heavy_time z₀ r
    change s.val+1=j at v
    by_cases u : s = i₀
    · have g₁ : a = (e i₀).val := y.symm.trans (congrArg (fun s => (e s).val) u)
      rw [g₁] at r
      exact done _ r
    have d : s.val ≠ i₀.val := mt Fin.ext u
    have z : i₀.val < s.val := by omega
    obtain ⟨q,d,P',θ,Z,m',_⟩ := run.past s (by omega)
    rw [← y,q] at l
    have n : γ (e i₀).val i < address N n s.val :=
      w.trans_le (address_mono z)
    exact ih s.val (by omega) (by omega) z
      ((m'.flow u₁).retain _ (mem_pool.mpr ⟨k,l⟩) (n.trans_le (Nat.le_add_right _ _)))

theorem quiet (Y : Mem F) (j : ℕ) (b : j < t) (p : i₀.val < j) :
    Script.change (actions G u₁ j) Y (γ (e i₀).val i) = Y (γ (e i₀).val i) := by
  obtain ⟨_,d,P,θ,Z,h,_⟩ := run.past ⟨j,b.trans_le run.segment⟩ b
  have w := (old_wire run used (p.trans b)).trans_le (address_mono p)
  exact h.quiet u₁ Y _ (dormant z₀ run done used _ b p) (.inl (w.trans_le (Nat.le_add_right _ _)))

end Pass
end Bottom
end NR15.Flag.Ordered
