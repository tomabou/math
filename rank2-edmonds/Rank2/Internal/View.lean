import Rank2.Internal.Read

/-! Assembling the small coefficient vectors from the two current
surfaces. The same interface works for dense and delayed reads. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge
open Surface ChartPoly

structure View (A : Wire) (m : ℕ) where
  layout : Code A (Layout m)
  parents : Code A (Parents m)
  lower : Fetch A m
  upper : Fetch A m
  base : Code A (Point m)
  witness : Code A (Point m)

namespace View

variable {A : Wire} {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {w h : ℕ} {D : View A m} {x : A K} {p : Fin m → Fin m}
    {M N : Surface m K} {u v : Fin m → K}

structure Ready (g : Gauge K) (D : View A m) (x : A K)
    (p : Fin m → Fin m) (M N : Surface m K) (u v : Fin m → K) (w h : ℕ) : Prop where
  layout : Cost g D.layout x vector 0 0
  parents : Cost g D.parents x p 0 0
  lower : ReadsAt g D.lower x M w h
  upper : ReadsAt g D.upper x N w h
  base : Cost g D.base x u 0 h
  witness : Cost g D.witness x v 0 h

def edge (D : View A m) (r i : Fin m) : Code A (Face 3) :=
  Read.chart D.lower D.layout (.addr r) (D.parents.atIdx i) (.addr i)

def site (D : View A m) (r : Fin m) : Code A (Face 3) :=
  Read.chart D.upper D.layout (.addr r) (.addr r) (.addr r)

def payload (D : View A m) (r : Fin m) : Option (Fin m) → Code A Payload
  | none => .pair (D.witness.atIdx r) (D.site r)
  | some i => .pair (D.base.atIdx r) (D.edge r i)

theorem Ready.addr (g : Gauge K) (x : A K) (i : Fin m) (h : ℕ) :
    Cost g (.addr i) x i 16 h := (Cost.addr g x i).weaken (by decide) (Nat.zero_le _)

theorem Ready.edge (hD : D.Ready g x p M N u v w h) (r i : Fin m) :
    Cost g (D.edge r i) x (M.chart r (p i) i) (Read.partW w) h :=
  Read.chart_ok hD.lower hD.layout (addr g x r 0)
    ((hD.parents.get i).weaken (by decide) le_rfl) (addr g x i 0)

theorem Ready.site (hD : D.Ready g x p M N u v w h) (r : Fin m) :
    Cost g (D.site r) x (N.chart r r r) (Read.partW w) h :=
  Read.chart_ok hD.upper hD.layout (addr g x r 0) (addr g x r 0) (addr g x r 0)

theorem Ready.payload (hD : D.Ready g x p M N u v w h) (r : Fin m) (i : Option (Fin m)) :
    Cost g (D.payload r i) x (payloads p r M N u v i) (2+Read.partW w) h := by
  cases i with
  | none => exact ((hD.witness.get r).pair (hD.site r)).weaken le_rfl (max_le le_rfl le_rfl)
  | some i => exact ((hD.base.get r).pair (hD.edge r i)).weaken le_rfl (max_le le_rfl le_rfl)

abbrev Ix (m : ℕ) := Option (Fin m) × Mark

def count (m : ℕ) := (m+1)*6

def order (m : ℕ) : Fin (count m) ≃ Ix m :=
  (Online.Numbered.code (I := Ix m)).symm

def formulas (D : View A m) (r : Fin m) : Code A (Table (Fin (count m)) (Point 7)) :=
  .tab fun j => .seq (D.payload r (order m j).1) (program (order m j).2)

def tests (p : Fin m → Fin m) (r : Fin m) (M N : Surface m K) (u v : Fin m → K)
    (j : Fin (count m)) :=
  let L := payloads p r M N u v (order m j).1
  coefficients L.2 L.1 (order m j).2

def formulaW (m w : ℕ) := count m * (2+Read.partW w+overhead+2)
def formulaH (h : ℕ) := max h (overhead*(h+1))

theorem Ready.formulas (hD : D.Ready g x p M N u v w h) (r : Fin m) :
    Cost g (D.formulas r) x (tests p r M N u v) (formulaW m w) (formulaH h) := by
  have hh (j : Fin (count m)) :
      Cost g ((D.payload r (order m j).1).seq (program (order m j).2)) x
        (tests p r M N u v j) (2+Read.partW w+overhead) (formulaH h) := by
    let L := payloads p r M N u v (order m j).1
    have hp := hD.payload r (order m j).1
    have hm : Small g h (L.2 : Surface 3 K) := hp.low.2
    have hu : height g L.1 ≤ h := hp.low.1
    have hh := coefficients_cost hm hu (order m j).2
    exact hp.seq ⟨hh.1,hh.2⟩
  simpa only [View.formulas,Fintype.card_fin,formulaW] using Cost.table hh

theorem all_survive {t : K} {r : Fin m}
    (h : ∀ i, (∃ y, Fast.value (tests p r M N u v i) y ≠ 0) →
      Fast.value (tests p r M N u v i) t ≠ 0) : Protected p r M N u v t := by
  intro i j
  have he := h ((order m).symm (i,j))
  simpa only [tests,Equiv.apply_symm_apply] using he

end View
end Rank2.Internal.Bridge
