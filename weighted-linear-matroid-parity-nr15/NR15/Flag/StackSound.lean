import NR15.Flag.StackPlan
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Payments


open NR53 NR53.Snapshot NR15.Digit NR15.Flag NR15.Flag.Tail NR15.Mid
open NR15.Tier.Study (span radius radius_bound)
open Finset
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {δ : ℝ}
  {t : Stage F} {n d q k j f m h : ℕ} {u : Port.Data F} {x : Digit.Frame F}
  {V W : t.Snapshot} {X Y : Selection t.pairs} {S₀ : Selection t.rows}
open NR15.Spine
variable {i : ℕ} {Z S : Type}
open NR15.Ages NR15.Tenure NR15.Boundary
variable {l a w p D : ℕ} {c c' : Mem ℕ} {U : t.Snapshot}
local notation "R" => radius t
local notation "cube" => radius t * radius t * radius t


namespace Plan
variable {r : Plan F Z} {base : Stage F → ℝ}



variable {E : Z → Mem ℕ}

theorem paid_day {z y : Sheet t} {u v : Z}
    (b : Bill t r.n (r.f t) (r.p t) r.d r.D z y q)
    (a : k + R*R*pool (r.d+2) (E v) ≤ (r.d+5)*q + R*R*pool (r.d+2) (E u)) :
    ∃ m, Next t 1 z.view z.view.marks y.view y.view.marks m ∧
      k / r.unitSize t + r.reserve E t y v / r.unitSize t ≤
      r.reserve E t z u / r.unitSize t + m := by
  obtain ⟨m,x,h⟩ := b.step
  refine ⟨m,x,normalize (r.unit_pos t) ?_⟩
  have p := Nat.mul_le_mul_left (r.d+5) h
  rw [mul_add,mul_add,← mul_assoc _ _ m] at p
  unfold reserve unitSize B
  omega

theorem Checked.works (a : r.Checked E) : (r.stack E).Works r.n := by
  constructor
  · exact fun _ => Nat.zero_lt_one
  · intro t V u e
    have h := Sheet.opening e (r.f t) (r.p t) r.d r.D
    obtain ⟨g,w⟩ := a.start t V u e
    simp only [stack,loop,sheet_mk,seed_view e,reserve,h.2,w,Stack.pool_empty,Nat.mul_zero,
      Nat.add_zero,Nat.zero_div]
    exact ⟨⟨trivial,h.1,g⟩,rfl,e.aligned,Nat.zero_le _⟩
  · intro t s g v
    obtain ⟨x,q,b,_,m⟩ := a.day t _ _ g.2 v
    simp only [stack,loop,sheet_mk]
    exact ⟨⟨trivial,b.ok,x⟩,paid_day (r:=r) (E:=E) b m⟩
  · rintro t ⟨_,y,z⟩ ⟨rfl,h⟩ v
    have m := a.still _ _ _ h v
    simp only [sheet_mk] at m
    simp only [stack,loop,sheet_mk,m,Nat.zero_div,and_self]
  · exact fun t s g h => a.finish t _ _ g.2 h

end Plan
end NR15.Payments

