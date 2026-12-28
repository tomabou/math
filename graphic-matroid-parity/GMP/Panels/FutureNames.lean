import GMP.Panels.FutureFrame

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


open UMP.Shell.Chain

abbrev Prior (B : h.Bag) := Fin B.days × Scene.Day.Cell k

abbrev Paid (B : h.Bag) := Fin B.days × Fin 2

abbrev Combined (B : h.Bag) (Q : UMP.Selection m) (D : Finset (Fin n)) :=
  V (Prior B) (Paid B) ⊕ V (Extra B Q) (Fresh B D)

noncomputable def together : Combined B Q D → h.Terminal :=
  Sum.elim B.log.frame (offer f).frame

noncomputable def field : Prior B ⊕ Extra B Q → h.Group × ℕ × SignalSpace n m
  | inl i => ((B.log.slot i).group,(B.log.slot i).step,(B.log.slot i).signal)
  | inr i => (i.1,step i,addition h Q i.1 (step i))

theorem get_slot (i : Slots (h.lengths Q)) :
    ∃ j : Prior B ⊕ Extra B Q,
      field j = (i.1,i.2.val+1,display B Q i) := by
  rw [display]
  split
  · next e =>
    obtain ⟨j,eq⟩ := B.reg.place_bij.2 ⟨i.1,⟨i.2.val,e⟩⟩
    have group : (B.log.slot j).group = i.1 := congrArg Sigma.fst eq
    have stage : (B.log.slot j).step-1 = i.2.val :=
      congrArg (fun j : Slots B.log.height => j.2.val) eq
    have pos := (B.log.slot j).live.2.1
    refine ⟨inl j,?_⟩
    rw [field,← eq,B.reg.get,group,show (B.log.slot j).step = i.2.val+1 by omega]
  · next e =>
    have lt : i.2.val - B.count i.1 < h.lengths Q i.1 - B.count i.1 := by
      have := i.2.isLt
      omega
    let j : Extra B Q := ⟨i.1,⟨i.2.val-B.count i.1,lt⟩⟩
    have eq : step j = i.2.val+1 := by
      change B.count i.1+(i.2.val-B.count i.1)+1 = _
      omega
    exact ⟨inr j,by rw [field,eq]⟩

end Forecast
end GMP.Panels.FrozenChart

