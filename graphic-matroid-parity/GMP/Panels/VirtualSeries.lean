import GMP.Panels.VirtualScans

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

def loc (g : h.Group) (j : ℕ) (b : Bool) (q : Option (Node n m)) : Row n m :=
  ⟨(2*h.index g j q + b.toNat) % numRows n m,
    Nat.mod_lt _ (by unfold numRows numRecords Tree.capacity; omega)⟩

noncomputable def copiesAt (g : h.Group) (j : ℕ) : List (Option (Node n m)) :=
  none :: (h.itinerary.filter (fun x => decide (h.copy g j (some x)))).map some

noncomputable def series (g : h.Group) (j : ℕ) (b : Bool) :=
  (h.copiesAt g j).map (h.loc g j b)

def keyOrder (_h : FrozenChart G s t k a) : Option (Node n m) → Option (Node n m) → Prop
  | none, some _ => True
  | some x, some y => _h.scanBefore x y
  | _, _ => False

theorem loc_eq (d : h.Draft) (b : Bool) :
    h.loc d.group d.step b d.key = h.position (.inr d) b := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt (h.position (.inr d) b).isLt

theorem loc_none (live : h.present g j) (b : Bool) :
    h.loc g j b none = h.position (.inr ⟨g,j,none,live,by cases g <;> trivial⟩) b :=
  h.loc_eq ⟨g,j,none,live,by cases g <;> trivial⟩ b

theorem loc_value (live : h.present g j) (e : h.copy g j q) (b : Bool) :
    (h.loc g j b q).val = 2*h.index g j q + b.toNat := by
  exact congrArg Fin.val (h.loc_eq ⟨g,j,q,live,e⟩ b)

theorem copy_none (g : h.Group) (j : ℕ) : h.copy g j none := by cases g <;> trivial

theorem loc_inj {g' : h.Group} {q' : Option (Node n m)}
    (l : h.present g i) (lx : h.copy g i q) (l' : h.present g' j) (ly : h.copy g' j q')
    (eq : h.loc g i b q = h.loc g' j c q') : g = g' ∧ i = j ∧ q = q' ∧ b = c := by
  obtain ⟨p,rfl⟩ := h.position_inj
    ((h.loc_eq ⟨g,i,q,l,lx⟩ b).symm.trans (eq.trans (h.loc_eq ⟨g',j,q',l',ly⟩ c)))
  simp only [Sum.inr.injEq,Draft.mk.injEq] at p
  exact ⟨p.1,p.2.1,p.2.2,rfl⟩

theorem copiesAt_mem : q ∈ h.copiesAt g j ↔ h.copy g j q := by
  cases q with
  | none => simp [copiesAt,h.copy_none]
  | some x =>
    simp only [copiesAt,List.mem_cons,List.mem_map,List.mem_filter,Option.some.injEq,
      Option.some_ne_none,false_or,decide_eq_true_eq,h.itinerary_mem]
    constructor
    · rintro ⟨y,⟨_,key⟩,rfl⟩; exact key
    intro key
    refine ⟨x,⟨?_,key⟩,rfl⟩
    cases g with
    | inl J => exact (show h.scanned J j x from key).2.1
    | inr => exact False.elim key

theorem copiesAt_sorted (g : h.Group) (j : ℕ) :
    (h.copiesAt g j).Pairwise h.keyOrder := by
  rw [copiesAt,List.pairwise_cons,List.pairwise_map]
  refine ⟨?_,h.itinerary_sorted.filter _⟩
  intro q m
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp m
  trivial

theorem copiesAt_simple (g : h.Group) (j : ℕ) :
    (h.copiesAt g j).Nodup := by
  apply (h.copiesAt_sorted g j).imp
  rintro a _ e rfl
  cases a with
  | none => exact e
  | some x => exact (lt_irrefl _) e

theorem series_simple (live : h.present g j) (b : Bool) :
    (h.series g j b).Nodup := by
  apply (h.copiesAt_simple g j).map_on
  intro x mx y my eq
  exact (h.loc_inj live (h.copiesAt_mem.mp mx) live (h.copiesAt_mem.mp my) eq).2.2.1

end GMP.Panels.FrozenChart
