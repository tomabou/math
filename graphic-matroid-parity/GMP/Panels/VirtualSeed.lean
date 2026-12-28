import GMP.Panels.VirtualPartition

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

def tied (r : Row n m) := Seed.tied (h.word r) r.val

noncomputable def shade (r : Row n m) : Row n m := if h.tied r then h.chief r else r

noncomputable def frontOf (keep : Row n m → Prop) : Front (Row n m) :=
  ⟨fun r => decide (keep r),h.shade⟩

theorem tied_iff (r : Row n m) :
    h.tied r = true ↔ 3 ≤ (h.word r).kind ∧ (h.word r).entranceHigh = true ∧
      second r = false := by
  simp only [tied,Seed.tied,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
  have eq : second r = false ↔ r.val % 2 = 0 := by simp [second]
  rw [eq]

theorem shade_value (r : Row n m) :
    (h.shade r).val = if h.tied r then (h.word r).zeroId else r.val := by
  rw [shade]
  split
  · next hit =>
    obtain ⟨high,_,left⟩ := (h.tied_iff r).mp hit
    obtain ⟨J,j,e⟩ := h.shell_at high
    have info := h.shell_at_info e
    obtain ⟨q,m,eq,t⟩ := e
    have u := (congrArg h.chief eq).symm.trans (h.loc_chief t m)
    rw [u,h.zero_loc t.1,left,info.2.2.2]
    rfl
  rfl

theorem seed_fits : Seed.Fits h.pack.1.1 (h.frontOf h.allocatedRow) := by
  refine ⟨h.row_count,?_⟩
  intro r
  refine Prod.ext ?_ (h.shade_value r).symm
  apply Bool.eq_iff_iff.mpr
  simp only [Seed.Fields,frontOf,decide_eq_true_eq]
  rfl

theorem tied_at (e : h.shellAt J j r) :
    h.tied r = true ↔ h.lowExit (.inl J) j ∧ second r = false := by
  rw [h.tied_iff,and_iff_right (h.shell_at_info e).1]
  obtain ⟨q,m,eq,t⟩ := e
  have read := (congrArg h.unpack eq).symm.trans (h.loc_read t m)
  rw [h.word_of read]
  exact and_congr_left' (h.draft_level _).2

theorem same_tied (same : h.same r w) : h.tied r = h.tied w := by
  rcases h.peer_cases same with rfl|⟨J,j,e,f,eq⟩
  · rfl
  apply Bool.eq_iff_iff.mpr
  rw [h.tied_at e,h.tied_at f,eq]

theorem shade_peer (r : Row n m) : h.same r (h.shade r) := by
  rw [shade]
  split
  · exact Eq.symm ((h.mem_order (r := h.chief r) (w := r)).mp
      (by rw [h.order_chief]; exact h.mem_order.mpr rfl))
  rfl

theorem shade_eq (e : h.shade r = h.shade w) : h.same r w :=
  (h.shade_peer r).trans ((congrArg h.chief e).trans (h.shade_peer w).symm)

theorem shade_of (same : h.same r w) (tied : h.tied r = true) :
    h.shade r = h.shade w := by
  rw [shade,shade,← h.same_tied same,ite_eq_left tied,ite_eq_left tied,same]

theorem singleton_of (eq : h.shade r = h.shade w) (off : h.tied r ≠ true) :
    r = w := by
  have no := h.same_tied (h.shade_eq eq)
  rwa [shade,shade,← no,ite_eq_right off,ite_eq_right off] at eq

end GMP.Panels.FrozenChart
