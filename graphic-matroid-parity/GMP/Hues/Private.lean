import GMP.Hues.Rate
import GMP.Hues.Prepare
import GMP.Hues.Answer

/-!
# Private queries on a fixed batch

All rows, including inactive slots, take part in the initial counting
sort. A cursor test reads the current keep bit and the logical color
through the shared registry. Each probe preserves the registry exactly.
The credit for relabeling its classes belongs only to the registry.
-/

namespace GMP.Hues.Private

open GMP.Cost GMP.Panels GMP.Queries GMP.Search GMP.Search.Ordered.Input
open GMP.Panels.FrozenChart GMP.Shell.Meta

/-- Uniform proof constants. Neither is a parameter of the programs. -/
noncomputable def price := prepare_bound.choose*47 + probe_bound.choose

variable {n m k : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : UMP.HI.State (Node n m) Bit} {a : Frozen.Archive}

theorem prepare_linear (h : FrozenChart G s t k a) (u : Front (Row n m)) :
    let v := prepare h.pack.1.1
    v.1.1 = h.pack.1.1 ∧ valid h u v.1.2 ∧
      v.2 + bank v.1.2 ≤ prepare_bound.choose * (numRows n m + 1) :=
  prepare_bound.choose_spec _ h.seed_fits.size u

theorem prepare_spec (size : Schedule.Compact n m)
    (h : FrozenChart G s t k a) (u : Front (Row n m)) :
    let v := prepare h.pack.1.1
    v.1.1 = h.pack.1.1 ∧ valid h u v.1.2 ∧ v.2 + bank v.1.2 ≤ price * (m * Time.width n) := by
  obtain ⟨eq,ok,bill⟩ := prepare_linear h u
  refine ⟨eq,ok,bill.trans ?_⟩
  refine (Nat.mul_le_mul_left _ (Hues.rows size)).trans ?_
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)

variable {h : FrozenChart G s t k a} {u : Front (Row n m)} {x : Roster} {z : Hues.State}

theorem probe_constant (r : valid h u x) (ok : Hues.Valid u z) (p : Request) :
    let v := probe ((x,z),p)
    valid h u v.1.1.1 ∧ v.1.1.2 = z ∧ Answer h u p v.1.2 ∧
      v.2 + bank v.1.1.1 ≤ bank x + price := by
  obtain ⟨live,eq,hit,bill⟩ := probe_bound.choose_spec r ok p
  exact ⟨live,eq,answer h u p _ hit,bill.trans (Nat.add_le_add_left (Nat.le_add_left _ _) _)⟩

theorem probe_spec (size : Schedule.Compact n m) (r : valid h u x) (ok : Hues.Valid u z)
    (d : ℕ) (b : Bool) (f : Bands.Filter) (ban : Classes.Ban) :
    let v := probe ((x,z),d,b,f,ban)
    valid h u v.1.1.1 ∧ v.1.1.2 = z ∧ Answer h u (d,b,f,ban) v.1.2 ∧
      v.2 + bank v.1.1.1 ≤ bank x + price * Time.width n := by
  obtain ⟨live,eq,hit,bill⟩ := probe_constant r ok (d,b,f,ban)
  exact ⟨live,eq,hit,bill.trans (Nat.add_le_add_left
    (Nat.le_mul_of_pos_right _ (Time.width_pos size.npos)) _)⟩

end GMP.Hues.Private
