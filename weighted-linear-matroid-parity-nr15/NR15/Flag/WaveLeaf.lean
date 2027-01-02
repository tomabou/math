import NR15.Flag.WaveMove

/-! At a singleton leaf the scheduled rows constitute exactly
the input to the proved slot routine. -/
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

namespace Wave
variable {Q : Feed F} {Φ : Duo (Forms F N)} {V : Duo (Grid F)}
    {δ : ℝ} {j₂ j₃ : ℕ}

variable {K : Type} {τ : Reprice.Task K N} {f : Fin m → K} {pay : Fin m → ℤ}
    {A : Matrix (Fin N) (Fin N) F} (r : Profile M x τ f)
    {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    (pos : 0 < δ)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (z₁ : Schedule r.sound M ℓ e₀)
    (p : Population r.sound M e₀ n Q ψ Φ)


include r p
theorem location (i : Fin L) :
    position (frame Q G i.val j₀ V) = (e₀ i).val.val := p.slot i

theorem request_value (i : Fin L) :
    request (frame Q G i.val j₀ V) =
      wireIn M (e₀ i).val.val (address N n i.val) G (sample Q i.val V) := by
  change wireIn (panel Q) (place Q i.val) (address (width Q) (Wave.start Q) i.val)
    G (sample Q i.val V) = _
  rw [p.panel,p.slot,p.width,p.start]

include light ok calendar grows pos z₁
theorem leaf_real (current : Running r.sound M e₀ y s n G ξ γ ψ i₀.val)
    (u : Live e₀ n ξ γ ψ Q Φ i₀.val (i₀.val+1) V) :
    ∃ Y ξ' γ', Leaf J δ (frame Q G i₀.val (i₀.val+1) V) Y
        (budget δ e₀ Q i₀.val (i₀.val+1)) ∧
      Running r.sound M e₀ y s n (data Y) ξ' γ' ψ (i₀.val+1) ∧
      Extends e₀ i₀.val G ξ γ (data Y) ξ' γ' := by
  let x := frame Q G i₀.val (i₀.val+1) V
  obtain ⟨o,ξ',γ',v,b,w⟩ := submit r light ok calendar grows pos z₁ current
    (offered z₁ p u)
  have f : data (conclude x o) = push G (e₀ i₀).val.val i₀.val o := by
    change push G (place Q i₀.val) i₀.val o = _
    rw [p.slot]
  refine ⟨conclude x o,ξ',γ',?_,f.symm ▸ b,f.symm ▸ w⟩
  rw [Leaf,ite_eq_left (show lo x < hi x from Nat.lt_succ_self _)]
  have g := leaf_cost pos i₀ e₀ Q
  refine ⟨budget_floor pos _ _ _ _,o,?_,⟨_,?_,(le_add_of_nonneg_right (by positivity)).trans g⟩,rfl⟩
  · have q : pending Q i₀.val ≤ 3*N := Nat.mul_le_mul_left _ (pale_full (p.layout i₀))
    refine (Nat.cast_le.mpr q).trans (le_trans ?_ g)
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact (le_add_of_nonneg_right zero_le_one).trans (le_add_of_nonneg_left (slot_pos pos _ _))
  rw [request_value r p]
  exact v

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
