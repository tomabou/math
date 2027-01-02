import NR15.Wind.Solid
import NR15.Pine.Form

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

open NR53.Repair.Actual.Old NR15.Canopy

def First (n : ℕ) (y : Refill.File F) (b l : ℕ) :=
  ∀ k i, k < i → i < l → Cedar.Top n y.tape (b+i+1) (b+k) →
    ∃ u ∈ area n y.tape (b+k), ∀ v ∈ area n y.tape (b+i), v < u

theorem first (h : ∀ k < l, Step x y R (a+k) (b+k))
    (p : ∀ ⦃i j u v⦄, R i u → R j v → i < j → v > u)
    (s : Canopy.Sorted m x.tape) (e : Cedar.Legal n y.tape) :
    First n y b l := by
  intro k i g d q
  have v : a+i < x.tape.1 := (h i d).old
  have f := g.trans d
  have t : a+k < a+i := Nat.add_lt_add_left g a
  obtain ⟨u,r₀,_⟩ := e.named _ (h k f).next
  obtain ⟨j,y₀⟩ := (h k f).onto _ r₀
  have m₀ : j ∈ area m x.tape (a+k) := ((h k f).mask _ _ y₀).mpr r₀
  have z : ∀ c, a+k < c → c ≤ a+i → area m x.tape (a+k) ⊆ area m x.tape c → False := by
    intro c r j' w
    have a₀ := h (c-a) (by omega)
    rw [Nat.add_sub_of_le (by omega : a ≤ c)] at a₀
    exact Set.disjoint_left.mp (q.end_at (b+(c-a)) (by omega) (by omega))
      r₀ ((a₀.mask _ _ y₀).mp (w m₀))
  rcases s _ _ (Nat.zero_le _) t v with w|⟨c,y₁,y₂,w,_,i₀,z₀,u₀⟩
  · exact False.elim (z _ t le_rfl w)
  obtain rfl : a+k = c := y₁.eq_or_lt.resolve_right (fun l => z _ l y₂.le w)
  obtain ⟨u',m₁⟩ := (h k f).cover _ z₀
  refine ⟨u',((h k f).mask _ _ m₁).mp z₀,?_⟩
  intro v₀ q₀
  obtain ⟨j₀,r⟩ := (h i d).onto _ q₀
  exact p r m₁ (u₀ j₀ (((h i d).mask _ _ r).mpr q₀))


end NR53.Branched.Rescan.Renew.Glue
