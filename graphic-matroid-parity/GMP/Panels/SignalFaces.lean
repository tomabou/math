import GMP.Panels.SignalEncoding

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

def descending (g : h.Group) (j : ℕ) (b : Bool) : Prop :=
  h.lowExit g j ∧ b = false

noncomputable def north (g : h.Group) (j : ℕ) (b : Bool) (C : SignalSpace n m) :=
  if h.descending g j b then h.inlet g j else h.outlet g j C

noncomputable def south (g : h.Group) (j : ℕ) (b : Bool) (C : SignalSpace n m) :=
  if h.descending g j b then h.outlet g j C else h.inlet g j

noncomputable def upper (r : Row n m) (actual : Bool) : h.Terminal :=
  match h.unpack r with
  | some (.inr d) =>
    h.north d.group d.step (second r) (h.encoding d.group d.key actual)
  | _ => none

noncomputable def lowerFace (r : Row n m) (actual : Bool) : h.Terminal :=
  match h.unpack r with
  | some (.inr d) =>
    h.south d.group d.step (second r) (h.encoding d.group d.key actual)
  | some (.inl z) => h.supply z.val
  | none => none

theorem upper_at (t : h.readyAt g j b) (e : h.copy g j q) (f : Bool) :
    h.upper (h.loc g j b q) f = h.north g j b (h.encoding g q f) := by
  rw [upper,h.loc_read t e,h.loc_side t.1 e]

theorem lower_at (t : h.readyAt g j b) (e : h.copy g j q) (f : Bool) :
    h.lowerFace (h.loc g j b q) f = h.south g j b (h.encoding g q f) := by
  rw [lowerFace,h.loc_read t e,h.loc_side t.1 e]

theorem split_levels (t : h.readyAt g j b) (C : SignalSpace n m) :
    h.age (h.south g j b C) = h.indexLevel g j ∧
    h.age (h.north g j b C)+h.indexLevel g j = 2*k+2 := by
  have bound := h.extent t.1
  have top := t.2
  rw [north,south]
  split_ifs with e
  · rw [h.age_out t.1.2.1,h.age_in t.1.2.1,indexLevel,min_eq_left ((h.lower t.1).mpr e.1)]
    unfold inAltitude altitude
    omega
  rw [h.age_out t.1.2.1,h.age_in t.1.2.1]
  unfold descending lowExit at e
  simp only [indexLevel,inAltitude,altitude] at top e ⊢
  cases b <;> simp at top e <;> omega

theorem lower_age (r : Row n m) (f : Bool) : h.age (h.lowerFace r f) = h.rank r := by
  rw [lowerFace]
  rcases read : h.unpack r with _|z|d
  · rw [rank,h.empty_word (h.unpack_empty.mp read)]; rfl
  · rw [h.rank_of read]; rfl
  rw [h.rank_of read]
  exact (h.split_levels (h.ready read) _).1

theorem upper_age (pos : 0 < h.rank r) (f : Bool) :
    h.age (h.upper r f) + h.rank r = 2*k+2 := by
  rw [upper]
  rcases read : h.unpack r with _|z|d
  · rw [rank,h.empty_word (h.unpack_empty.mp read)] at pos
    exact (Nat.lt_irrefl 0 pos).elim
  · rw [h.rank_of read] at pos
    exact (Nat.lt_irrefl 0 pos).elim
  rw [h.rank_of read]
  exact (h.split_levels (h.ready read) _).2

theorem unpack_draft (pos : 0 < h.rank r) : ∃ d, h.unpack r = some (.inr d) := by
  rcases read : h.unpack r with _|z|d
  · rw [rank,h.empty_word (h.unpack_empty.mp read)] at pos
    exact (Nat.lt_irrefl 0 pos).elim
  · rw [h.rank_of read] at pos
    exact (Nat.lt_irrefl 0 pos).elim
  exact ⟨d,rfl⟩

theorem unpack_origin (live : h.allocatedRow r) (low : h.rank r = 0) :
    ∃ z, h.unpack r = some (.inl z) := by
  rcases read : h.unpack r with _|z|d
  · exact (h.unpack_empty.mp read live).elim
  · exact ⟨z,rfl⟩
  exact (Nat.ne_of_gt (h.index_bounds d.live).1 ((h.rank_of read).symm.trans low)).elim

end GMP.Panels.FrozenChart

