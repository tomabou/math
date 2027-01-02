import NR15.Tier.RbRead
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Mid.Fir.Fast
open Contacts Finset
open NR53.Branched Rescan.Period Rescan.Period.Partition Phys Wedge Wedge.Recover
open Wedge.Spin Wedge.Spin.Deferred Wedge.Spin.Deferred.Nested
open Matrix Skew
open scoped Classical
variable {n : ℕ} {F : Type} [Field F] [DecidableEq F]
  {α : Structure (Fin n)} {c : Upper (Fin n)}
  {π f σ : Fin n → ℤ} {root pin ρ : Fin n → Fin n}
  {s : Fin n → Bool} {r : Bool}
  {P : FamilyOut F (Fin n)}
  {A₀ : Wedge.Ext F (Fin n → F) ≃ₗ[F] Wedge.Ext F (Fin n → F)}
  {A : Form F (Fin n → F)} {i j : Fin n}

open Book.Double
variable {u : Supply F} {live : Mem Bool} {δ : ℝ} {solve : Book.Solver F} {k : ℕ}

open NR15.Tier.Track NR15.Height

variable {V : Type} [Fintype V] [DecidableEq V]
  {L : V → Set (Fin n)} {Δ : Finset (Fin n)}
  {κ τ : Archive F (Fin n)} {β : ℤ} {cut : ℕ → Option ℤ}
  {m t : V → ℕ}


def Global (κ : Archive F (Fin n)) (π : Fin n → ℤ) (Δ : Finset (Fin n)) :=
  ∀ ⦃τ β cut⦄, Regraded κ τ β π (↑Δ) → Touches τ cut (↑Δ) →
    ∑ i ∈ range τ.count, tally τ cut i ≤ 32*(Δ.card:ℤ)

theorem many (a : ∀ g, Interval κ (L g) (m g) (t g))
    (apart : ∀ g h, g ≠ h → Disjoint (L g) (L h))
    (covers : ∀ i ∈ Δ, ∃ g, i ∈ L g)
    (rev : Regraded κ τ β π (↑Δ)) (hit : Touches τ cut (↑Δ)) :
    ∑ i ∈ range τ.count, tally τ cut i = ∑ g, Cost τ cut (m g) (t g) := by
  have f (i) (h : i ∈ range τ.count) :
      tally τ cut i = ∑ g, if i ∈ Ico (m g) (t g) then tally τ cut i else 0 := by
    by_cases z : cut i = none
    · have e : tally τ cut i = 0 := by
        rw [tally,ite_eq_left (show linked τ cut i from .inl z),z]
        rfl
      simp [e]
    have q := mem_range.mp h
    have q₀ := q.trans_eq rev.count
    obtain ⟨j,j₀,j₁⟩ := hit _ q z
    obtain ⟨g,p⟩ := covers j j₀
    have y (g) := (a g).places _ q₀ j ((rev.zones _ q₀ _).mp j₁)
    rw [sum_eq_single g]
    · rw [ite_eq_left ((y g).mpr p)]
    · intro h _ ne
      exact ite_eq_right fun v => Set.disjoint_left.mp (apart _ _ ne) ((y h).mp v) p
    simp
  rw [sum_congr rfl f,sum_comm]
  apply sum_congr rfl
  intro g _
  have r : (range τ.count).filter (fun i => i ∈ Ico (m g) (t g)) = Ico (m g) (t g) := by
    ext i
    rw [mem_filter,mem_range,and_iff_right_iff_imp]
    exact fun z => ((mem_Ico.mp z).2.trans_le (a g).valid).trans_eq rev.count.symm
  rw [← sum_filter,r]
  rfl

theorem member_marks {i : Fin n} {L Δ : Set (Fin n)}
    (h : i ∈ marks L Δ) : i ∈ L ∧ i ∈ Δ := (mem_filter.mp h).2

theorem many_count (apart : ∀ g h, g ≠ h → Disjoint (L g) (L h))
    (Δ : Finset (Fin n)) :
    ∑ g, (marks (L g) (↑Δ)).card ≤ Δ.card := by
  have d : ((univ : Finset V) : Set V).PairwiseDisjoint (fun g => marks (L g) (↑Δ)) := by
    intro g _ h _ ne
    exact disjoint_left.mpr fun i a b => Set.disjoint_left.mp (apart _ _ ne)
      (member_marks a).1 (member_marks b).1
  rw [←card_biUnion d]
  exact card_le_card fun i e => by
    obtain ⟨g,_,a⟩ := mem_biUnion.mp e
    exact (member_marks a).2

theorem basic (a : ∀ g, Interval κ (L g) (m g) (t g))
    (apart : ∀ g h, g ≠ h → Disjoint (L g) (L h))
    (covers : ∀ i ∈ Δ, ∃ g, i ∈ L g)
    (d : ∀ ⦃τ β cut⦄, Regraded κ τ β π (↑Δ) → Touches τ cut (↑Δ) →
      ∀ g, Cost τ cut (m g) (t g) ≤ 32*((marks (L g) (↑Δ)).card:ℤ)) :
    Global κ π Δ := by
  intro τ β cut rev hit
  rw [many a apart covers rev hit]
  apply le_trans (sum_le_sum fun g _ => d rev hit g)
  rw [←mul_sum]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact_mod_cast many_count apart Δ

end NR53.Recovery.Mid.Fir.Fast
