import NR15.Flag.Flatten

/-! Every write of a given address agrees with the semantic record. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Numerical.Flatten
open NR53 NR15.Run NR15.Root.DNS Finset
open scoped Classical
variable {F X Y I : Type} [Field F] [DecidableEq F]
    {ι : Type} {a : ι → X} {T : ι → ℝ}
    {c : X → Ids} {d : X × ℕ → ℕ} {z : X → Y}
    {e : (X × ℕ) × ℕ → ℕ} {v : (X × ℕ) × ℕ → Y}
    {x : X} {i j p q n : ℕ}


def Placed (W : Table Y) (p : ℕ) (y : Y) := p ∈ Tile.names W.1 ∧ W.2 p = y

variable {W : Table Y} {u : X × ℕ} {y : Y}

theorem placed_send (w : ∀ j < n, e (u,j) = p → v (u,j) = y)
    (at₀ : Placed W p y ∨ ∃ j < n, e (u,j) = p) :
    Placed (send e v u W n) p y := by
  induction n with
  | zero =>
    rcases at₀ with r|⟨_,h,_⟩
    · exact r
    omega
  | succ n ih =>
    by_cases a : e (u,n) = p
    · refine ⟨a ▸ hit n (Nat.lt_succ_self _),?_⟩
      change store _ (e (u,n)) (v (u,n)) p = _
      rw [← a,store_same,w _ (Nat.lt_succ_self _) a]
    have r := ih (fun j h => w _ (by omega)) (by
      rcases at₀ with r|⟨j,h,r⟩
      · exact .inl r
      exact .inr ⟨j,lt_of_le_of_ne (Nat.le_of_lt_succ h) (fun t => a (t ▸ r)),r⟩)
    refine ⟨?_,(store_other _ _ (Ne.symm a)).trans r.2⟩
    obtain ⟨j,b,m⟩ := mem_image.mp r.1
    exact mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp b)),
      (store_other _ _ (mem_range.mp b).ne).trans m⟩

theorem placed (w : ∀ k < n, ∀ j < d (key c x k),
    e (key c x k,j) = p → v (key c x k,j) = y)
    (at₀ : ∃ k < n, ∃ j < d (key c x k), e (key c x k,j) = p) :
    Placed (built c d z e v x n) p y := by
  induction n with
  | zero =>
    obtain ⟨k,h,_⟩ := at₀
    omega
  | succ n ih =>
    apply placed_send (w n (Nat.lt_succ_self _))
    obtain ⟨k,u,q⟩ := at₀
    by_cases b : k = n
    · exact .inr (b ▸ q)
    exact .inl (ih (fun j t => w j (by omega)) ⟨k,by omega,q⟩)

end NR15.Flag.Numerical.Flatten

