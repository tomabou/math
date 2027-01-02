import NR15.Flag.CourseProgress

/-! Complete static solution of all physical slots. -/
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

namespace Course
open Sight
variable {a₀ a₁ : Fold.Slot x}

open Numerical
variable {K : Type} {τ : Reprice.Task K N} {f : (Fin m) → K}
    {A : Matrix (Fin N) (Fin N) F} {pay : Fin m → ℤ} (r : Profile M x τ f)
    {e₀ : Fin L ≃ Fold.Bucket r.sound ℓ}
    (sch : Schedule r.sound M ℓ e₀)

variable {J : Relay.Solver F} (ok : NR15.Root.TF.Sound F J)
    (calendar : Begins x A τ f pay s y 0) (grows : Growing N x 0)
    {δ : ℝ} (pos : 0 < δ) {z z' : State F}
local notation "x₁" => ((M,N,Level.count x,m) : Task F)

include light r ok calendar grows pos
theorem iterate (t : ℕ) (b : t ≤ count N) :
    ∃ Z : ℕ → State F, ∃ ξ γ ψ,
      Z 0 = beginWith (x₁) ∧
      (∀ i < t, Step J δ (((x₁),i),Z i) (Z (i+1)) (fare δ N (Level.count x))) ∧
      Finished r.sound M y s t (Z t) ξ γ ψ := by
  induction t with
  | zero =>
    exact ⟨fun _ => beginWith (x₁),_,_,_,rfl,fun i h => (Nat.not_lt_zero _ h).elim,fresh⟩
  | succ t ih =>
    obtain ⟨Z,ξ,γ,ψ,a,v,w⟩ := ih (Nat.le_of_succ_le b)
    obtain ⟨e,g⟩ := scheduled r t
    obtain ⟨z',ξ',γ',ψ',p,k⟩ := solve_level light r g ok calendar grows pos w b
    let Y := fun j => if j ≤ t then Z j else z'
    refine ⟨Y,ξ',γ',ψ',(ite_eq_left (Nat.zero_le _)).trans a,?_,?_⟩
    · intro i h
      dsimp only [Y]
      rw [ite_eq_left (Nat.le_of_lt_succ h)]
      by_cases u : i = t
      · subst i; rw [ite_eq_right (Nat.not_succ_le_self _)]
        exact p
      have q : i+1 ≤ t := by omega
      rw [ite_eq_left q]
      exact v i q
    dsimp only [Y]
    rw [ite_eq_right (Nat.not_succ_le_self _)]
    exact k

theorem solve :
    ∃ z ξ γ ψ,
      Solves J δ (x₁) z (price δ N (Level.count x) m) ∧
      Finished r.sound M y s (count N) z ξ γ ψ := by
  obtain ⟨Z,ξ,γ,ψ,h,v,m⟩ := iterate light r ok calendar grows pos (y:=y) _ le_rfl
  exact ⟨_,_,_,_,⟨le_rfl,Z,h,rfl,v⟩,m⟩

omit light r ok calendar grows pos in
theorem Finished.all (p : Finished b₀ M y s (count N) z ξ γ ψ) (a : Fold.Slot x) :
    Printed x y s (top a) (hub b₀ a) (z.2.1.1.1 a.val)
      z.2.1.1.2 z.1 (limit b₀ a) (ξ a) (γ a) :=
  p.ready a (Nat.lt_succ_of_le (lev_le _ _))

end Course
end Pass
end Bottom
end NR15.Flag.Ordered
