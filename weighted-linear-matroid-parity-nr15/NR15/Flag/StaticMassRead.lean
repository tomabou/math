import NR15.Flag.StaticSlotRead

/-! Bound a static stage by its light-side size. The hypothesis
on the target order allows arbitrary sublists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Ordered.TF
open NR53 NR15.Root.Flag NR15.Tier Finset Submodule Module
open scoped Classical
variable {F I J : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
    {w : Sequence I F} {tip : J → I} {ord : J → ℕ}
    {pos : J → Fin w.length} {s : I → ℤ}
    {i j n : ℕ} {p r : Fin w.length}
    {x y : I → F} {b t : ℤ}


open Roster
variable {K : Matrix I I F} {h : I → I} {f : I → F}
    {ρ : I → ℕ} {H : Finset I} {χ : I → Bool} {cost : I → ℤ}
    {e : I → ℕ} {a : ℕ} {q : I → I → F}
    {z : Roster.Sheet F} {key : J → ℕ}

namespace Linked
variable [Nonempty J] (l : Linked z e H w tip ord key pos)
    (g : Wires.Honors K h f ρ H e χ cost a w z.2.1 q z.2.2)
    {v : J}
local notation "c" => braid l g


variable {d : Bool} {m y : Mem F}

include l g in
theorem bounded (a : ℕ → J) (x : Static.Book F) (t : ℕ)
    (sorted : ∀ i j, i ≤ j → j < (Static.listAt x t).1 → ord (a i) ≤ ord (a j))
    (uses : ∀ i < (Static.listAt x t).1,
      (Static.choice x t ((Static.listAt x t).2 i)).1 =
        (Roster.op (board z) d (key (a i))).1) :
    Static.mass x t ≤ (#(univ.filter fun i => i ∉ H ∧ (d = false ∨ χ i = true))+1)*2 := by
  let S := (range (c).stack.1).filter fun i => d = false ∨ χ (tip ((c).route.entry i)) = true
  let tick := fun i => phase (board z) d (key (a i))
  have u : Loom.Runs (Static.original x t) 0 S tick := by
    constructor
    · intro i j p q h
      exact (uses i p).trans ((congrArg (fun k => wire (board z) (k-1)) h).trans (uses j q).symm)
    · intro i j _ e
      obtain ⟨b,_,k⟩ := (l.phase_at g).mp e
      exact mem_filter.mpr ⟨mem_range.mpr b,k⟩
    intro i j k a₀ b₀ p m e
    cases y : tick i with
    | zero => exact (m y).elim
    | succ h =>
      obtain ⟨r,w,b⟩ := (l.phase_at g).mp y
      have m₁ := ((l.phase_at g).mp (e.symm.trans y)).2.1
      exact (l.phase_at g).mpr ⟨r,⟨w.1.trans (sorted _ _ a₀ (b₀.trans_lt p)),
        (sorted _ _ b₀ p).trans m₁.2⟩,b⟩
  apply u.bound.trans
  apply Nat.mul_le_mul_right
  apply Nat.add_le_add_right
  convert l.sources g (fun w => d = false ∨ w = true) using 1 <;> congr 2
  ext
  simp only [S,mem_filter]

end Linked
end NR15.Flag.Ordered.TF
