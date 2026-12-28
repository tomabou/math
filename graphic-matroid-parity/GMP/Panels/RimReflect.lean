import GMP.Panels.RimSeparate
import GMP.Panels.RimPlug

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


theorem tested (sol : B.Solves c₁ C) (cy : C y ≠ 0)
    (tie : B.gauge v + h.age c₁ = 2*k+1) :
    Harmonic.face t (B.testRow v) y = B.load (B.endpoint v) y := by
  obtain ⟨p,e,n⟩ := B.endpoint_now v
  rw [e,B.now_load n,← e]
  by_cases my : y ∈ B.region v
  · rw [B.internally_null my,B.internally_quiet my]
  rw [Harmonic.face,audible,B.endpoint_signal]
  exact sum_congr rfl fun x _ => B.test_external sol cy my tie x

theorem posed (sol : B.Solves c₁ C) (tie : B.gauge v + h.age c₁ = 2*k+1)
    (x : Node n m) :
    B.portRow v x * B.load c₁ x = B.testRow v x * Harmonic.face t C x := by
  by_cases mx : x ∈ B.W
  · rw [sol.solves _ mx]
    by_cases nz : B.load c₁ x = 0
    · simp [nz]
    have le := B.load_level nz
    by_cases eq : h.level x = B.gauge v
    · rw [B.test_leading eq]
    have a : B.portRow v x = 0 := not_not.mp (mt (B.row_level (v := v)) eq)
    have b : B.testRow v x = 0 := by
      by_contra ne
      have := B.test_bound ne
      omega
    simp [a,b]
  have a := not_not.mp (mt (B.port_here v x) mx)
  have b := not_not.mp (mt (B.test_here v x) mx)
  simp [a,b]

theorem reflect (sol : B.Solves c₁ C) (unused : B.Unused c₁)
    (tie : B.gauge v + h.age c₁ = 2*k+1) :
    h.plate (B.endpoint v) c₁ = ∑ y, C y * B.load (B.endpoint v) y := by
  rw [h.swap_contact,← B.plate_port unused (v := v) (by omega),
    sum_congr rfl (fun x _ => B.posed sol tie x),Harmonic.symmetric]
  apply sum_congr rfl
  intro y _
  by_cases cy : C y = 0
  · simp [cy]
  rw [B.tested sol cy tie]


end Bag
end GMP.Panels.FrozenChart

