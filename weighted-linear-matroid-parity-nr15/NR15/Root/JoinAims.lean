import NR15.Root.Verdict

/-! Two-probe transfer through a rank-one interface. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.Flag
open NR53 NR53.Skew Matrix Finset Schur
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {h : I → I}
  
  {S T Q U : Finset I}


namespace Symbol
open NR15.DP Finset
variable {V R X Y P Q U₀ N : Finset ℕ}
    {A B : Columns F} {a b c d : Col F} {i j k n : ℕ} {r : F}

variable {u v w : ℕ → ℕ}

variable {L M : Log F} {t : Tag F} {e : Hint F} {S₀ : Option (Finset ℕ)}

variable {Z Z' Z₀ : Finset ℕ} {p : ℕ → Prop} {out : ℕ → Finset ℕ}

variable {H₀ : Log F} {D₀ W : Finset ℕ} {l : ℕ}

def forkLog (k : ℕ) (L M H : Log F) := L ++ (raises {k} M ++ H)

theorem transfer (p : Best R (Pair V A a b) P) (e : ∀ i ∈ R, c i = b i) :
    Best R (Pair V A a c) P := by
  apply Best.swap
  apply p.swap.transfer
  intro Q q
  exact ⟨fun t => t.change fun _ m => e _ (q m),
    fun t => t.change fun _ m => (e _ (q m)).symm⟩

variable (g₀ : Scene R V X Y A) (d₀ : Y = keep Z A)
  (l₀ : Loud X A c d k Z Z₀ L)
include g₀ d₀ l₀

theorem Loud.outcome
    (m : Y = keep Z₀ A → ∀ {T}, award A M = some T → Best R (Pair V A (A k) d) T)
    (h : Y = keep Z₀ A → award A M = none →
      ∀ {T}, award A H₀ = some T → Best R (Pair V A c d) T)
    (v : award A (forkLog k L M H₀) = some P) :
    Best R (Pair V A c d) P := by
  unfold forkLog at v
  cases t : award A L with
  | some p =>
    rw [award_left t,Option.some.injEq] at v
    exact v ▸ l₀.won g₀ d₀ t
  | none =>
    have y := (l₀.failed g₀ d₀ t).1
    rw [award_right t] at v
    cases e : award A M with
    | some q =>
      have r : award A (raises {k} M) = some (insert k q) := by
        rw [award_raise,e]
        simp [union_comm]
      rw [award_left r,Option.some.injEq] at v
      exact v ▸ (l₀.first g₀ d₀ t (m y e)).1
    | none =>
      rw [award_right (show award A (raises {k} M) = none by rw [award_raise,e]; rfl)] at v
      exact h y e v

theorem Loud.pending (v : award A (forkLog k L M H₀) = none) :
    Y = keep Z₀ A ∧ award A M = none ∧ award A H₀ = none := by
  unfold forkLog at v
  cases t : award A L with
  | some p => rw [award_left t] at v; contradiction
  | none =>
    rw [award_right t] at v
    refine ⟨(l₀.failed g₀ d₀ t).1,?_⟩
    cases e : award A (raises {k} M) with
    | some p => rw [award_left e] at v; contradiction
    | none =>
      rw [award_right e] at v
      rw [award_raise,Option.map_eq_none_iff] at e
      exact ⟨e,v⟩

end Symbol
end NR15.Root.Flag
