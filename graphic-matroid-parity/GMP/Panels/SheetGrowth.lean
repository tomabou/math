import GMP.Panels.SheetStack
import GMP.Panels.SheetRoots
import GMP.Panels.SheetPrefix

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

open Scene.Day

namespace Roll

variable {h} {d : ℕ} {p : h.Roll d} {q : h.Batch}

theorem outside (old : p.Regular h.plate) (next : (p.push q).Regular h.plate)
    (i : Cell k) : p.height (q.slot i).group < (q.slot i).step := by
  by_contra! below
  obtain ⟨⟨j,w⟩,g,t⟩ := old.exists_slot (q.slot i).live.2.1 below
  have eq := next.occupied (i := (j.succ,w)) (j := (0,i))
    (by rw [p.tail_slot,p.head_slot,g]) (by rw [p.tail_slot,p.head_slot,t])
  exact Fin.succ_ne_zero j (congrArg Prod.fst eq)

theorem outside_root (next : (p.push q).Regular h.plate) (i : Fin 2) :
    (q.origin i).val ∉ p.spent := by
  intro inside
  obtain ⟨⟨j,w⟩,eq⟩ := Sheet.spent_iff.mp inside
  have bad := next.root (a₁ := (j.succ,w)) (a₂ := (0,i))
    (by rw [p.tail_origin,p.head_origin]; exact Subtype.ext eq)
  exact Fin.succ_ne_zero j (congrArg Prod.fst bad)

theorem spent (p : h.Roll d) (q : h.Batch) : (p.push q).spent = p.spent ∪ q.spent := by
  ext x
  rw [mem_union]
  constructor
  · intro mem
    obtain ⟨i,rfl⟩ := Sheet.spent_iff.mp mem
    rcases p.cases_origin q i with ⟨j,e⟩|⟨j,e⟩
    · exact .inl (Sheet.spent_iff.mpr ⟨j,congrArg Subtype.val e⟩)
    exact .inr (Sheet.spent_iff.mpr ⟨j,congrArg Subtype.val e⟩)
  exact Or.rec (fun e => (p.tail q).spent e) (fun e => (p.head q).spent e)

theorem previous (p : h.Roll d) (q : h.Batch)
    {j : ℕ} (gt : p.height g < j) (eq : j ≤ (p.push q).height g)
    (next : (p.push q).Regular h.plate) :
    ∃ i, (q.slot i).group = g ∧ (q.slot i).step = j := by
  obtain ⟨u,a,b⟩ := next.exists_slot ((Nat.zero_le _).trans_lt gt) eq
  rcases p.cases_slot q u with ⟨i,t⟩|⟨i,t⟩
  · have lim := p.height_at i
    rw [t,a,b] at lim
    omega
  exact ⟨i,by rw [t,a],by rw [t,b]⟩

end Roll
end GMP.Panels.FrozenChart
