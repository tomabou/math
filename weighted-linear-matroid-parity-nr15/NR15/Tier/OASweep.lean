import NR15.Tier.OASeed
/-! Reverse-section scan. Its progress potential is additive
under partition into disjoint coordinate sets. -/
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

variable {L : List (Section I F)} {b : Section I F} {l : Mem (Label F)}
  {c₀ : ℝ} {z' : State} {k : ℕ}

def Back (e : I → ℕ) (L : List (Section I F)) (l : Mem (Label F)) :=
  ∀ j (m : j < L.length), Spells e L[j] (l (L.length-1-j))
def Work (γ : Service F) (a : Input F) (l : Mem (Label F)) (k : ℕ) (z : State) (t : ℝ) :=
  ∃ s : ℕ → State, ∃ c : ℕ → ℝ, s 0 = seed a ∧ s k = z ∧
    (∀ j < k, 1 ≤ c j ∧ Serve γ ((env a,l j),s j) (s (j+1)) (c j)) ∧
    (∑ j ∈ range k, c j) ≤ t

theorem Back.head (p : Back e (b::L) l) : Spells e b (l L.length) := by
  have y := p 0 (by simp)
  change Spells e b (l (L.length+1-1-0)) at y
  simpa using y

theorem Back.tail (p : Back e (b::L) l) : Back e L l := by
  intro j m
  have q := p (j+1) (by simpa)
  simpa [show L.length - (j+1) = L.length - 1 - j by omega] using q

theorem Work.snoc (a₀ : Work γ a l k z t) (u : 1 ≤ c₀)
    (m : Serve γ ((env a,l k),z) z' c₀) :
    Work γ a l (k+1) z' (t+c₀) := by
  obtain ⟨s,c,b,d,n,g⟩ := a₀
  refine ⟨store s (k+1) z',store c k c₀,by simpa [store_other _ _ (Nat.succ_ne_zero k).symm],
    store_same ..,?_,?_⟩
  · intro j r
    rw [store_other _ _ r.ne]
    by_cases h : j = k
    · subst j
      rw [store_same,store_same,d]
      exact ⟨u,m⟩
    rw [store_other _ _ h,store_other _ _ (by omega : j+1 ≠ k+1)]
    exact n j (by omega)
  rw [sum_range_succ,store_same,show ∑ j ∈ range k, store c k c₀ j =
      ∑ j ∈ range k,c j from sum_congr rfl (fun j y => store_other _ _ (mem_range.mp y).ne)]
  exact add_le_add g le_rfl

theorem spend_nonneg (χ : I → Bool) (S : Finset I) (q : 1 ≤ Z₀) :
    0 ≤ spend χ S Z₀ := by unfold spend; positivity

theorem spend_diff (χ : I → Bool) (p : S ⊆ Q) :
    spend χ (Q \ S) Z₀ + spend χ S Z₀ = spend χ Q Z₀ := by
  have u : dark χ (Q \ S) ∪ dark χ S = dark χ Q := by
    rw [dark,dark,← filter_union,sdiff_union_of_subset p];rfl
  have m : Disjoint (dark χ (Q \ S)) (dark χ S) :=
    disjoint_sdiff.symm.mono (filter_subset _ _) (filter_subset _ _)
  have k : #(Q \ S) + #S = #Q := by
    rw [← card_union_of_disjoint disjoint_sdiff.symm,sdiff_union_of_subset p]
  have v : #(dark χ (Q \ S)) + #(dark χ S) = #(dark χ Q) := by
    rw [← card_union_of_disjoint m,u]
  unfold spend
  rw [← k,← v]
  push_cast
  ring

theorem closed_diff (q : AllOrNone h Q) (p : AllOrNone h S) :
    AllOrNone h (Q \ S) := by
  intro i m j b
  obtain ⟨y,n⟩ := mem_sdiff.mp m
  exact mem_sdiff.mpr ⟨q _ y _ b,fun k => n (p _ k _ b.symm)⟩

end NR15.Tier.OA
