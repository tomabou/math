import NR15.Flag.WaveLeaf

/-! Execute one complete binary schedule down to arbitrary
singleton and empty leaves. Each internal node transfers both
colors only after its left subproblem has completed. -/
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


include light r ok calendar grows pos z₁ p
theorem tree (d₁ : ℕ)
    (current : Running r.sound M e₀ y s n G ξ γ ψ t₀)
    (inp : Live e₀ n ξ γ ψ Q Φ t₀ j₀ V)
    (valid : t₀ ≤ j₀) (inside : j₀ ≤ L) (room : j₀-t₀ ≤ 2^d₁) :
    ∃ Y ξ' γ', CDQ.Route left (Leaf J δ) (Cross δ) d₁
        (frame Q G t₀ j₀ V) Y (toll δ e₀ Q t₀ j₀ d₁) ∧
      Running r.sound M e₀ y s n (data Y) ξ' γ' ψ j₀ ∧
      Extends e₀ t₀ G ξ γ (data Y) ξ' γ' := by
  induction d₁ generalizing G ξ γ V t₀ j₀ with
  | zero =>
    have w : toll δ e₀ Q t₀ j₀ 0 = budget δ e₀ Q t₀ j₀ := by
      simp [toll,budget]; ring
    rw [w]
    rcases eq_or_lt_of_le valid with rfl|u
    · refine ⟨frame Q G t₀ t₀ V,ξ,γ,.leaf (budget_floor pos _ _ _ _) ?_,current,Extends.refl⟩
      rw [Leaf,ite_eq_right (show ¬lo (frame Q G t₀ t₀ V) < hi (frame Q G t₀ t₀ V) from lt_irrefl _)]
      exact ⟨budget_floor pos _ _ _ _,rfl⟩
    have m : j₀ = t₀+1 := by simp only [pow_zero] at room;omega
    subst j₀
    obtain ⟨Y,ξ',γ',h,b,c⟩ := leaf_real (i₀:=⟨t₀,inside⟩) light r ok calendar grows pos z₁ p current inp
    exact ⟨Y,ξ',γ',.leaf (budget_floor pos _ _ _ _) h,b,c⟩
  | succ d ih =>
    let m := t₀+(j₀-t₀)/2
    have a : t₀ ≤ m := Nat.le_add_right _ _
    have b : m ≤ j₀ := by unfold m;omega
    rw [pow_succ] at room
    obtain ⟨X,v,g₀,h₁,r₁,u⟩ := ih current (fun z => (inp z).left b) a (b.trans inside)
      (by unfold m; omega)
    have l : Live e₀ n v g₀ ψ Q Φ t₀ j₀ V :=
      fun z => Loaded.next u (inp z) le_rfl
    have c := right_live z₁ p r₁ l a
    obtain ⟨Y,v₁,g₁,h₂,r₂,u₂⟩ := ih r₁ c b inside (by unfold m;omega)
    refine ⟨Y,v₁,g₁,?_,r₂,u.trans u₂ a⟩
    rw [toll_split a b]
    refine .node (w:=X) (v:=frame Q (data X) m j₀ (through Q (data X) t₀ m j₀ V))
      (budget_floor pos e₀ Q t₀ j₀) h₁ ?_ h₂
    refine ⟨through Q (data X) t₀ m j₀ V,?_,?_,rfl⟩
    all_goals
      have k (z : Bool) : send (frame Q G t₀ j₀ V) (data X) z =
          crossPort Q (data X) t₀ m j₀ V z := by
        unfold crossPort
        rw [show m-t₀ = (j₀-t₀)/2 by unfold m;omega]
        rfl
      rw [k]
      exact crossing (V:=V) z₁ p pos r₁ a b _

end Wave
end Pass
end Bottom
end NR15.Flag.Ordered
