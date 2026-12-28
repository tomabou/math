import GMP.Panels.SignalSiblings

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

def Supported :=
  ∀ (e : h.Badge) (d : h.Draft), P.on e.row → h.unpack e.row = some (.inr d) →
    ∀ q, h.blend d.group (h.encoding d.group d.key e.actual) q ≠ 0 →
      h.copy d.group d.step q ∧ P.on (h.loc d.group d.step (second e.row) q)

noncomputable def weights (P : h.Scene) (e : h.Badge) (w : Row n m) : Bit :=
  if P.on e.row then
    match h.unpack e.row with
    | some (.inr d) =>
      ∑ q, if h.loc d.group d.step (second e.row) q = w then
        h.blend d.group (h.encoding d.group d.key e.actual) q else 0
    | _ => 1
  else 1

theorem sum_at (stable : P.Supported) (live : P.on e.row)
    (read : h.unpack e.row = some (.inr d)) (A : Row n m → Bit) :
    ∑ w ∈ P.peers e.row, P.weights e w * A w =
    ∑ q, h.blend d.group (h.encoding d.group d.key e.actual) q *
      A (h.loc d.group d.step (second e.row) q) := by
  simp only [weights,ite_eq_left live,read,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  by_cases nz : h.blend d.group (h.encoding d.group d.key e.actual) q ≠ 0
  · obtain ⟨valid,on⟩ := stable e d live read q nz
    rw [sum_eq_single_of_mem _ (P.peers_add live read valid on)]
    · rw [ite_eq_left rfl]
    intro w _ ne
    rw [ite_eq_right ne.symm,zero_mul]
  simp [not_ne_iff.mp nz]

theorem sum_use (stable : P.Supported) (live : P.on e.row)
    (read : h.unpack e.row = some (.inr d)) (A : Row n m → Bit) (B : Option (Node n m) → Bit)
    (use : ∀ q, h.copy d.group d.step q →
      P.on (h.loc d.group d.step (second e.row) q) →
      A (h.loc d.group d.step (second e.row) q) = B q) :
    ∑ w ∈ P.peers e.row, P.weights e w * A w =
    ∑ q, h.blend d.group (h.encoding d.group d.key e.actual) q * B q := by
  rw [P.sum_at stable live read]
  apply sum_congr rfl
  intro q _
  by_cases nz : h.blend d.group (h.encoding d.group d.key e.actual) q ≠ 0
  · obtain ⟨valid,on⟩ := stable e d live read q nz
    rw [use q valid on]
  rw [not_ne_iff.mp nz,zero_mul,zero_mul]

end Scene

end GMP.Panels.FrozenChart

