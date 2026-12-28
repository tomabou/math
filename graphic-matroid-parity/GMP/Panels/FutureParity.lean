import GMP.Panels.Future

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

namespace Forecast

variable {h} {B : h.Bag} (f : B.Forecast D Q)


include f

theorem active (g : h.Group) (pos : 0 < h.lengths Q g) : h.odd g := by
  let w : Shell.Display (h.lengths Q) (SignalSpace n m) :=
    fun j => h.last j.1 (part h.group Q j.1)
  have endpt : Shell.Terminal h.group h.last Q w := fun _ _ => rfl
  have yes := f.reg.active (tip := h.tipColor) endpt (levels f) (fun _ => Nat.sub_le 1 _) h.root_grade h.root_side g pos
  have cap := h.first_range g
  have eq : 2*k+1-(h.birth g+0) = h.level (h.first g) := by unfold birth; omega
  rw [eq,tipColor,side] at yes
  rw [odd,GMP.Shell.Layout.odd,h.positions.side]
  change h.level (h.first g) % 2 = 0 ↔ _
  cases c : (config G.matrix s).base (h.first g) <;> rw [c] at yes <;> simp at yes ⊢ <;> omega

theorem live (lo : 0 < j) (up : j ≤ h.lengths Q g) : h.present g j :=
  ⟨active f g (lo.trans_le up),lo,up.trans (span f g)⟩

end Forecast
end GMP.Panels.FrozenChart
