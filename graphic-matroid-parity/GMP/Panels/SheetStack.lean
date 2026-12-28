import GMP.Panels.DayCover
import GMP.Panels.SheetAppend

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

open UMP.Shell.Chain Scene.Day

abbrev Roll (h : FrozenChart G s t k a) (d : ℕ) :=
  h.Sheet (Fin d × Cell k) (Fin d × Fin 2)

abbrev Batch (h : FrozenChart G s t k a) := h.Sheet (Cell k) (Fin 2)

namespace Roll

variable {h} {d : ℕ} (p : h.Roll d) (q : h.Batch)

/-- Insert the new day at the front. -/
def push : h.Roll (d+1) where
  slot i := Fin.cons (α := fun _ => Cell k → h.Draft) q.slot (fun j c => p.slot (j,c)) i.1 i.2
  origin i := Fin.cons (α := fun _ => Fin 2 → ↥h.roots) q.origin (fun j c => p.origin (j,c)) i.1 i.2

theorem tail_slot (j : Fin d) (i : Cell k) :
    (p.push q).slot (j.succ,i) = p.slot (j,i) := by
  simp [push]

theorem tail_origin (j : Fin d) (i : Fin 2) :
    (p.push q).origin (j.succ,i) = p.origin (j,i) := by
  simp [push]

theorem head_slot (i : Cell k) : (p.push q).slot (0,i) = q.slot i := by simp [push]
theorem head_origin (i : Fin 2) : (p.push q).origin (0,i) = q.origin i := by simp [push]

theorem tail : p.Covers (p.push q) :=
  ⟨fun ⟨j,i⟩ => ⟨_,p.tail_slot q j i⟩,fun ⟨j,i⟩ => ⟨_,p.tail_origin q j i⟩⟩

theorem head : q.Covers (p.push q) :=
  ⟨fun i => ⟨_,p.head_slot q i⟩,fun i => ⟨_,p.head_origin q i⟩⟩

theorem cases_slot (i : Fin (d+1) × Cell k) :
    (∃ j, p.slot j = (p.push q).slot i) ∨ (∃ c, q.slot c = (p.push q).slot i) := by
  obtain ⟨j,i⟩ := i
  cases j using Fin.cases with
  | zero => exact .inr ⟨i,(p.head_slot q i).symm⟩
  | succ j => exact .inl ⟨(j,i),(p.tail_slot q j i).symm⟩

theorem cases_origin (i : Fin (d+1) × Fin 2) :
    (∃ j, p.origin j = (p.push q).origin i) ∨ (∃ c, q.origin c = (p.push q).origin i) := by
  obtain ⟨j,i⟩ := i
  cases j using Fin.cases with
  | zero => exact .inr ⟨i,(p.head_origin q i).symm⟩
  | succ j => exact .inl ⟨(j,i),(p.tail_origin q j i).symm⟩

theorem extend (old : p.Regular h.plate) (next : q.Regular p.residual) :
    (p.push q).Regular h.plate ∧ (p.push q).residual = Residue.after p.residual q.frame := by
  have add (X : Type) [Fintype X] : Fintype.card (Fin d × X) + Fintype.card X =
      Fintype.card (Fin (d+1) × X) := by
    rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,add_mul,one_mul]
  exact Sheet.append (p := p) (q := q) (z := p.push q) old next (add _) (add _) (p.tail q) (p.head q)

end Roll
end GMP.Panels.FrozenChart
