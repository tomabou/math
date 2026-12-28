import GMP.Panels.RealOriginal

/-!
# A common original-coordinate expansion for all badges

The two contacts use exactly the same weights. The determinant
can therefore be expanded before any original trial is made.
-/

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

namespace Scene

variable {h} (P : h.Scene) {e f : h.Badge}

open Commit

theorem trial_decompose (U : P.Permission) (live : P.on e.row)
    (high : 3 ≤ (h.word e.row).kind) (read : h.unpack e.row = some (.inr d))
    (b : Bool) (side : b = true ↔ descends h e.row) (i : h.Badge) :
    strand P.physical.A b e i =
      ∑ w ∈ P.peers e.row,
        h.mass (h.encoding d.group d.key e.actual) (h.keyAt w) * P.trial b w i := by
  rw [P.swing read side,P.trial_sum live read (P.permitted_mass U live high read e.actual)]
  by_cases see : P.faces b e.row i
  · simp only [against,ite_eq_left see]
    exact h.mix P.good _ _ _ _
  simp only [against,ite_eq_right see,mul_zero,sum_const_zero]

theorem seed_trial (U : P.Permission) (live : P.on r) (high : 3 ≤ (h.word r).kind)
    (V : Commit.Face h.Badge) (side : V.2.1 = true ↔ descends h r)
    (hit : V.value P.physical.A (h.token r) ≠ 0) :
    ∃ w ∈ P.peers r, V.trial P.physical.A (P.trial V.2.1 w) ≠ 0 := by
  by_contra! zero
  obtain ⟨d,read⟩ := h.unpack_draft (h.shell_rank high)
  let a := V.2.2.2.1
  let c := V.2.2.2.2
  let p := strand P.physical.A V.2.1 V.2.2.1
  have expand := P.trial_decompose (e := h.token r) U live high read V.2.1 side
  apply hit
  apply sub_eq_zero.mpr
  change strand _ _ (h.token r) a * p c = strand _ _ (h.token r) c * p a
  rw [expand a,expand c,sum_mul,sum_mul]
  apply sum_congr rfl
  intro w mem
  have eq : P.trial V.2.1 w a * p c = P.trial V.2.1 w c * p a :=
    sub_eq_zero.mp (zero w mem)
  rw [mul_assoc,eq,mul_assoc]

end Scene
end GMP.Panels.FrozenChart
