import NR15.Flag.MixBag
/-! Exact supports of variable-length lists, without an
injectivity assumption on the input addresses. -/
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

variable {W : Table Y} {u : X × ℕ}

theorem mem_send :
    p ∈ Tile.names (send e v u W n).1 ↔
      p ∈ Tile.names W.1 ∨ ∃ j < n, e (u,j) = p := by
  induction n with
  | zero => simp [send,scan]
  | succ n ih =>
    change p ∈ Tile.names (pushId (e (u,n)) (send e v u W n).1) ↔ _
    rw [Aux.Mix.push,mem_insert,ih]
    constructor
    · rintro (rfl|h|⟨j,l,t⟩)
      · exact .inr ⟨_,Nat.lt_succ_self _,rfl⟩
      · exact .inl h
      exact .inr ⟨j,by omega,t⟩
    rintro (h|⟨j,l,t⟩)
    · exact .inr (.inl h)
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|g
    · exact .inl t.symm
    exact .inr (.inr ⟨j,g,t⟩)

theorem mem_built :
    p ∈ Tile.names (built c d z e v x n).1 ↔
      ∃ i < n, ∃ j < d (key c x i), e (key c x i,j) = p := by
  induction n with
  | zero =>
    change p ∈ Tile.names (0,fun _ => 0) ↔ _
    simp [Tile.names]
  | succ n ih =>
    change p ∈ Tile.names (send e v (key c x n) (built c d z e v x n)
      (d (key c x n))).1 ↔ _
    rw [mem_send,ih]
    constructor
    · rintro (⟨i,g,t⟩|m)
      · exact ⟨i,by omega,t⟩
      exact ⟨n,by omega,m⟩
    rintro ⟨i,l,t⟩
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|g
    · exact .inr t
    exact .inl ⟨i,g,t⟩

theorem mem_table :
    p ∈ Tile.names (table c d z e v x).1 ↔
      ∃ i ∈ Tile.names (c x), ∃ j < d (x,i), e ((x,i),j) = p := by
  rw [table,mem_built]
  constructor
  · rintro ⟨i,l,t⟩
    exact ⟨_,mem_image.mpr ⟨i,mem_range.mpr l,rfl⟩,t⟩
  rintro ⟨i,l,t⟩
  obtain ⟨k,h,rfl⟩ := mem_image.mp l
  exact ⟨k,mem_range.mp h,t⟩

end NR15.Flag.Numerical.Flatten
