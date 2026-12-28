import GMP.Panels.VirtualRaw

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

def species : h.Tile → ℕ
  | .inl _ => 2
  | .inr d =>
    match d.group,d.key with
    | .inr _,_ => 1
    | .inl _,.some _ => 3
    | .inl _,.none => 4

theorem record_kind (v : h.Tile) : (h.info v).kind = h.species v := by
  rcases v with z | ⟨J|p,j,_|x,live,e⟩
  · rfl
  · simp only [info,record,h.shell_record,GMP.Shell.Layout.ordered]; split <;> rfl
  · simp only [info,record,h.shell_record,GMP.Shell.Layout.ordered]; split <;> rfl
  · simp only [info,record,h.direct_record,GMP.Shell.Layout.ordered]; split <;> rfl
  · exact False.elim e

theorem size_direct (live : h.present (.inr p) j) : j = 1 :=
  le_antisymm live.2.2 live.2.1

theorem same_scan (e : h.scanned J i x) (f : h.scanned K j y) (eq : num x = num y) :
    J = K ∧ i = j ∧ x = y := by
  obtain rfl := Names.injective eq
  obtain rfl := h.id_inj ((h.scan_owner e).symm.trans (h.scan_owner f))
  exact ⟨rfl,Nat.add_left_cancel (e.2.2.symm.trans f.2.2),rfl⟩

theorem injective_slot : Function.Injective h.slotId := by
  intro v w eq
  have same : h.species v = h.species w := by
    rw [← h.record_kind,← h.record_kind,← h.at_slot,← h.at_slot,eq]
  rcases v with z | ⟨J|p,i,_|x,live,e⟩ <;>
    rcases w with t | ⟨K|q,j,_|y,more,f⟩ <;>
    try contradiction
  all_goals simp [species] at same
  · change num (unitRow m (2*m+n) z.val) = num (unitRow m (2*m+n) t.val) at eq
    have u := Names.injective eq
    simp [unitRow] at u
    exact congrArg Sum.inl u
  · obtain ⟨rfl,rfl⟩ := h.zero_inj (J := J) (K := K) live.2.1 live.2.2 more.2.1 more.2.2 eq
    rfl
  · obtain ⟨rfl,rfl,rfl⟩ := h.same_scan (J := J) (K := K) (x := x) (y := y)
      (i := i) (j := j) e f eq
    rfl
  · change num (h.first (.inr p)) = num (h.first (.inr q)) at eq
    have u := Names.injective eq
    simp [first] at u
    obtain rfl := u
    obtain rfl := h.size_direct live
    obtain rfl := h.size_direct more
    rfl

end GMP.Panels.FrozenChart
