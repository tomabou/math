import GMP.Panels.RimLocal

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u : ℕ} {y : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}
  {W : Finset (Node n m)}

open Sum GMP.Search.Names GMP.Shell.Meta
open scoped Classical

variable {J K : h.Peak} {p : h.Loose} {g : h.Group} {z : Fin n}

variable {v : h.Tile} {d : h.Draft} {q : Option (Node n m)}
variable {b c : Bool} {r w : Row n m}

open Face.Stair

variable {c₁ c₂ : h.Terminal} {p₁ p₂ : h.Plug} {C E : SignalSpace n m}

namespace Bag

variable {h} (B : h.Bag)

variable {v w : B.Rim}


theorem outside_block (sol : B.Solves c₁ C) (cy : C y ≠ 0) (out : y ∉ B.region v)
    (nx : B.portRow v x ≠ 0) (eq : h.level y = h.age c₁)
    (edge : Pf.contact t x y ≠ 0) (grade : h.level x + h.level y = 2*k+1) :
    t.block x ≠ t.block y := by
  intro same
  have mx := h.row_support nx
  refine h.opposite_block (Physical.bit_ne.mp edge) grade
    (B.region_sep mx (sol.here y cy) out) (fun _ hi => h.row_above nx hi) ?_ same
  intro i hi hy
  let J : h.Peak := ⟨i,h.peak_iff.mpr hi⟩
  have act := h.scope_live mx hi (same.trans ((h.mem_top hi).mp hy).1)
  have busy := B.positive ((h.peak_used J).mpr act)
  have my : y ∈ h.zone J.val B.proposal := by
    rw [B.zone_W]
    exact mem_inter.mpr ⟨hy,sol.here y cy⟩
  have value := B.leading_active sol busy my eq cy
  rw [eq,← value]
  exact Nat.lt_add_of_pos_right busy

theorem test_external (sol : B.Solves c₁ C) (cy : C y ≠ 0) (out : y ∉ B.region v)
    (tie : B.gauge v + h.age c₁ = 2*k+1) (x : Node n m) :
    Pf.contact t y x * B.testRow v x = B.portRow v x * h.distant x y := by
  rw [show Pf.contact t y x = Pf.contact t x y from Pf.bit_symmetric t y x]
  by_cases hit : Pf.contact t x y = 0
  · simp [hit,distant]
  by_cases lead : h.level x = B.gauge v
  · rw [B.test_leading lead]
    by_cases nx : B.portRow v x = 0
    · simp [nx]
    have lo := h.across_level hit (B.region_sep (h.row_support nx) (sol.here _ cy) out)
    have hi := B.solution_level sol cy
    rw [distant,ite_eq_left (B.outside_block sol cy out nx (by omega) hit (by omega)),mul_comm]
  have off : B.testRow v x = 0 := by
    by_contra nx
    have lo := h.across_level hit (B.region_sep (B.test_region nx) (sol.here _ cy) out)
    have hi := B.test_bound nx
    have up := B.solution_level sol cy
    omega
  have quiet : B.portRow v x = 0 := not_not.mp (mt (B.row_level (v := v)) lead)
  simp [off,quiet]


end Bag
end GMP.Panels.FrozenChart
