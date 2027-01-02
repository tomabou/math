import NR15.Payments.Plan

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
variable {r : Plan F Z}

theorem seed_view (e : Initial t V u n) : seed t u = new t V := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q,_⟩ := e.ready
  rw [seed,q.snapshot]

theorem Sound.works (a : r.Sound) : r.loop.Works r.n := by
  constructor
  · exact fun _ => Nat.zero_lt_one
  · intro t V u e
    have h := Sheet.opening e (r.f t) (r.p t) r.d r.D
    simp only [loop,sheet_mk,seed_view e,h.2,Nat.zero_div]
    exact ⟨⟨trivial,h.1,a.start t V u e⟩,rfl,e.aligned,Nat.zero_le _⟩
  · intro t s g v
    have z := a.day t _ _ g.2 v
    simp only [loop,sheet_mk]
    exact ⟨⟨trivial,z.2.ok,z.1⟩,z.2.pays⟩
  · rintro t ⟨_,y,z⟩ ⟨rfl,h⟩ v
    have m := a.still _ _ _ h v
    simp only [sheet_mk] at m
    simp only [loop,sheet_mk,m,Nat.zero_div,and_self]
  · exact fun t s g h => a.finish t _ _ g.2 h

end Plan


end NR15.Payments
