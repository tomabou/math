import NR15.Root.Taken

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


variable {u : ℕ × Stack}
def dark (χ : I → Bool) (T : Finset I) := T.filter fun i => χ i = true
def pale (K : Matrix I I F) (h : I → I) (χ : I → Bool) (T : Finset I) :=
  ∃ i ∈ T, χ (h i) = false ∧ FreeAt K h χ T i

open Classical in
def rate (K : Matrix I I F) (h : I → I) (χ : I → Bool) (T : Finset I) :=
  2*(dark χ T).card + if pale K h χ T then 1 else 0

theorem upper_rate : rate K h χ T ≤ 2*(dark χ T).card+1 := by
  unfold rate; split <;> omega

theorem persists (w : ∀ i j, χ i = χ j → K i j = 0) (f : ∀ i ∈ S, χ i = false)
    (a : χ (h i) = false) (b : FreeAt K h χ (T \ S) i) (p : AllOrNone h S) (g : i ∉ S) :
    FreeAt K h χ T i := by
  rcases b with off|rel
  · left
    intro j m
    by_cases u : j ∈ S
    · exact w _ _ ((f j u).trans a.symm)
    exact off j (mem_sdiff.mpr ⟨m,u⟩)
  right
  intro j m z
  have t : j ∉ S := fun q => g (p _ q _ z.symm)
  obtain ⟨l,b,q,c⟩ := rel j (mem_sdiff.mpr ⟨m,t⟩) z
  refine ⟨l,b,q,fun j' m' => ?_⟩
  by_cases u : j' ∈ S
  · rw [w _ _ ((f _ u).trans b.symm),w _ _ ((f _ u).trans a.symm),mul_zero]
  exact c _ (mem_sdiff.mpr ⟨m',u⟩)

theorem Slice.strict (g : Slice K h χ e T S u)
    (w : ∀ i j, χ i = χ j → K i j = 0)
    (a : ∀ i, h (h i) = h i) : rate K h χ (T \ S) + 1 ≤ rate K h χ T := by
  have z : dark χ (T \ S) ⊆ dark χ T :=
    filter_subset_filter _ sdiff_subset
  by_cases q : ∃ i ∈ S, χ i = true
  · obtain ⟨i,m,c⟩ := q
    have d := card_lt_card (show dark χ (T \ S) ⊂ dark χ T from
      ⟨z,fun p => (mem_sdiff.mp (mem_filter.mp
        (p (mem_filter.mpr ⟨g.side m,c⟩))).1).2 m⟩)
    have t := upper_rate (K:=K) (h:=h) (χ:=χ) (T:=T \ S)
    unfold rate at *
    omega
  have f (i) (m : i ∈ S) : χ i = false := Bool.eq_false_iff.mpr (fun c => q ⟨i,m,c⟩)
  obtain ⟨i,m⟩ := g.ne
  have t := g.full _ m _ (a i)
  have b := f _ t
  have y : pale K h χ T ∧ ¬pale K h χ (T \ S) := by
    rcases g.taken with ⟨_,r⟩|⟨_,_,_,r⟩|⟨_,rfl,_⟩
    · refine ⟨⟨i,g.side m,b,(r _ (g.side m)).mp m⟩,?_⟩
      rintro ⟨j,c,l,s⟩
      exact (mem_sdiff.mp c).2 ((r _ (mem_sdiff.mp c).1).mpr
        (persists w f l s g.full (mem_sdiff.mp c).2))
    · exact (q r).elim
    refine ⟨⟨i,m,b,.inl (fun j u => w _ _ ((f j u).trans b.symm))⟩,?_⟩
    simp [pale]
  rw [rate,rate,ite_eq_right y.2,ite_eq_left y.1]
  exact Nat.add_le_add_right (by simpa using Nat.mul_le_mul_left 2 (card_le_card z)) _

end NR15.Root.DNS.Spine

