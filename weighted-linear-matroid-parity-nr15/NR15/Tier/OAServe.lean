import NR15.Tier.OAPrepare
/-! The first-kind section proof including the unreachable branch. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.OA
open NR53 NR53.Skew Matrix Finset NR15.Root.Schur
open NR15.Root.Flag NR15.Root.DNS NR15.Root.DNS.Spine
open scoped Classical
variable {F I : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I} {ρ ι κ : I → ℕ}
  {S T Q U X Y Z : Finset I} {f c g x y : I → F} {i j : I}
  {A B C : Sequence I F} {v : Note I F}

open NR15.Run RangeCheck
open NR15.Root.Flag.Wires (Result Mono)
variable {e : I → ℕ} {χ : I → Bool} {m n q : ℕ}

open NR15.Flag.Ordered.TF (emitted)
variable {r : Local F} {P R : Routes I} {w : Sequence S F}

variable {Z₀ t : ℝ} {a : Input F} {z : State} {u : Label F} {γ : Service F}

theorem serve (b : Engine γ n Z₀) (p : Valid K h e χ f ρ a) (h₀ : Fintype.card I ≤ n)
    (d : Covers χ S Z₀ t) (c₀ : Section.Cert K h (.first S i c))
    (m : NR15.Root.Flag.slice S c ⊆ Space K h Q f)
    (l : Later K (NR15.Root.Flag.slice S c) (Q \ S))
    (g : S ⊆ Q) (q : AllOrNone h (Q \ S))
    (v : Spells e (.first S i c) u) (s : Sealed K h e f ρ (Q \ S) z) :
    ∃ y, First γ ((env a,u),z) y t ∧ Sealed K h e f ρ Q y := by
  obtain ⟨A,r,j,k⟩ := b (Fintype.card_coe S |>.trans_le ((card_le_univ S).trans h₀))
    (ask_full p c₀ m l v)
  obtain ⟨x,w,o,b₀⟩ := reply p c₀ m l v j
  obtain ⟨B,P,g₀,a₀,l₀⟩ := s.built
  have e₀ : pin ((env a,u),z) = z.2 (e i) := congrArg z.2 v.2.2.1
  have m₀ := l₀ i
  have k₀ {R} (b : Update K (complete (A.map liftNote) (P i)) P R) :
      Ready K h Q f ρ (complete (A.map liftNote) (P i) ++ B) R := by
    have t := prepend_first p.stars q disjoint_sdiff g₀ c₀.1 c₀.2.1 l m x w b
    rwa [union_sdiff_of_subset g] at t
  cases h₁ : P i with
  | none =>
    rw [h₁,Points] at m₀
    refine ⟨z,⟨d.one,?_⟩,⟨B,P,?_,a₀,l₀⟩⟩
    · rw [e₀,m₀,ite_eq_right (by decide : false ≠ true)]
      exact ⟨d.one,rfl⟩
    rw [h₁] at k₀
    exact k₀ (trivial_update K P)
  | some Y =>
    rw [h₁,Points] at m₀
    obtain ⟨y,R,u₀,z₀,t₀,f₀⟩ := deliver p d b₀ o a₀ l₀ m₀.2
      (disjoint_sdiff.mono_right (routed g₀ h₁))
    rw [h₁] at k₀
    refine ⟨y,⟨d.one,?_⟩,⟨_,R,k₀ z₀,t₀,f₀⟩⟩
    rw [e₀,ite_eq_left m₀.1]
    refine ⟨d.one,r,_,k,d.local,?_⟩
    rw [endFirst,e₀]
    exact u₀

end NR15.Tier.OA
