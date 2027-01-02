import NR15.Wind.Match

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Renew.Glue

open Finset Matrix Module Skew Front Wedge Wedge.Spin Phys Classical
open Phys.Reader Ordinary Phase Repair.Actual Repair.Actual.Forest
open Refill Restitch Packing
variable {F : Type} [Field F] [DecidableEq F] {n m a b c d k l o j₀ : ℕ}
  {x y : Refill.File F} {κ κ' : Replace.Packet F}
  {R : Fin m → Fin n → Prop} {e : Fin m ↪ Fin n}
  {i j : Fin m} {u v : Fin n} {π : Fin n → ℤ}
  {r : ℕ → Fin m → ℕ} {s : ℕ → Fin n → ℕ}
  {L : Set (Fin n)}

open NR15
theorem won_copied (h : Covered x n a l L)
    (g : Copies n x.tape a y.tape b l) (d : b+l ≤ y.count)
    (u : Restitch.Ordering x n (order x n)) (win : Vote.Better x n (order x n))
    (v : ∀ i ∈ L, unused x i a ∧ unused y i b ∧ x.table.2 i.val = y.table.2 i.val)
    (p : k < l) :
    firstPlace y n (order y n) (b+k) := by
  have t : Window x y (back (Function.Embedding.refl (Fin n)) L)
      (order x n) (order y n) a b l := by
    refine ⟨back_unique _ _,u,default_rank _ _,⟨h.room,d⟩,?_,?_,fun _ h' => copy_step h g h'⟩
    · rintro _ _ i j ⟨rfl,_⟩ ⟨rfl,_⟩
      rw [natural,natural,natural,natural]
      exact id
    intro i u q
    have z : i = u := q.1
    subst u
    exact v i q.2
  exact t.wins win p


theorem won_pushed (g : Crop.Back.Inserted e (Refill.tag y n) (Refill.tag x m) b)
    (q : ∀ o < x.count, (x.flags o).1 < m) (order₀ : StrictMono e)
    (u : Restitch.Ordering x m (order x m)) (win : Vote.Better x m (order x m))
    (v : ∀ i, unused y (e i) b ∧ x.table.2 i.val = y.table.2 (e i).val)
    (j : k < x.count) : firstPlace y n (order y n) (b+k) := by
  have t : Window x y (fun i w => e i = w) (order x m) (order y n) 0 b x.count := by
    refine ⟨?_,u,default_rank _ _,⟨(Nat.zero_add _).le,g.size⟩,?_,?_,?_⟩
    · rintro i j _ _ rfl rfl
      exact e.injective.eq_iff.symm
    · rintro i j _ _ rfl rfl
      rw [natural,natural,natural,natural]
      exact fun h => order₀ (show i < j from h)
    · rintro i _ rfl
      exact ⟨fun _ h => (Nat.not_lt_zero _ h).elim,v i⟩
    intro k d
    rw [Nat.zero_add]
    exact pushed_step g d (q k d)
  exact t.wins win j



end NR53.Branched.Rescan.Renew.Glue
