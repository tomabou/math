import NR15.Tier.FoldTracked
/-! An exit inside one compressed run separates a white binary
child from the same continuing hub. The exit identifies a unique
slot globally, not just at the indicated logarithmic level. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Tier.Fold
open NR53 NR53.Packing NR53.Phys NR53.Phys.Bands NR53.Front Finset NR15.Run
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n d f k l m b : ℕ}
  {x : Cabinet F} {i j a : Fin n}

variable {q r s : Slot x} {p : Level.Sound n x}

def gate (p : Level.Sound n x) (q : Slot x) (i : Fin n) :=
  Level.boundary x (hub p q).val i.val

theorem gate_iff (a : top q ≤ d) (b : d ≤ bot q) :
    i ∈ Level.cell x d (hub p q) ↔ d < gate p q i :=
  Level.cell_iff p.own p.order (resident p (wide a b))

theorem limits (u : i ∈ Body p q \ Core p q) :
    top q < gate p q i ∧ gate p q i ≤ bot q := by
  obtain ⟨l,v⟩ := mem_sdiff.mp u
  exact ⟨(gate_iff le_rfl (depth p q)).mp (in_body.mp l),
    le_of_not_gt (fun h => v (in_core.mpr ((gate_iff (depth p q) le_rfl).mpr h)))⟩

theorem persists (u : i ∈ Core p q) (a : top q ≤ d) (b : d ≤ bot q) :
    i ∈ Level.cell x d (hub p q) :=
  (gate_iff a b).mpr (b.trans_lt ((gate_iff (depth p q) le_rfl).mp (in_core.mp u)))

theorem continues (u : i ∈ Body p q \ Core p q) :
    i ∈ Level.cell x (gate p q i - 1) (hub p q) ∧
      hub p q ∈ Level.cell x (gate p q i) (hub p q) ∧
      i ∉ Level.cell x (gate p q i) (hub p q) := by
  obtain ⟨l,b⟩ := limits u
  exact ⟨(gate_iff (by omega) (by omega)).mpr (by omega),
    resident p (wide l.le b),fun a => lt_irrefl _ ((gate_iff l.le b).mp a)⟩

theorem next_depth (u : i ∈ Body p q \ Core p q) : gate p q i ≤ Level.depth x i.val := by
  obtain ⟨a,b,c⟩ := continues u
  have g := limits u
  have h := persists (bottom p q) (d:=gate p q i-1) (by omega) (by omega)
  have z := (Level.step ((Level.layers p.own p.order _).tree _ ⟨i,a⟩) h
    (show gate p q i-1+1 ≤ Level.depth x (hub p q).val from by have := b.1; omega)).1 _ a
  omega

theorem pale (u : i ∈ Body p q \ Core p q)
    (h : i ∈ Level.cell x (gate p q i) j) :
    j ≠ hub p q ∧ (∀ a ∈ Level.cell x (gate p q i) j, Level.count x ≤ a.val) ∧
    ¬IndexStack.wide j (Level.cell x (gate p q i) j) := by
  obtain ⟨l,b⟩ := limits u
  have e : j ≠ hub p q := fun t => (continues u).2.2 (t ▸ h)
  have g (a) (m : a ∈ Level.cell x (gate p q i) j) : Level.count x ≤ a.val := by
    by_contra! k
    have o := within p (in_body.mp (mem_sdiff.mp u).1) h l.le m
    have y : a ∈ black x (Body p q) := mem_filter.mpr ⟨in_body.mpr o,k⟩
    rw [← same l.le b] at y
    exact e (Level.separate m (Set.mem_toFinset.mp (mem_filter.mp y).1))
  refine ⟨e,g,fun w => ?_⟩
  obtain ⟨a,m,z⟩ := Seen.row .self ((Level.layers p.own p.order _).tree _ ⟨i,h⟩) w
  exact (g a m).not_gt (Level.row_iff.mp z)

theorem pale_child (u : i ∈ Body p q \ Core p q) :
    ∃ j, i ∈ Level.cell x (gate p q i) j ∧ j ≠ hub p q ∧
      (∀ a ∈ Level.cell x (gate p q i) j, Level.count x ≤ a.val) ∧
      ¬IndexStack.wide j (Level.cell x (gate p q i) j) := by
  obtain ⟨j,h⟩ := (Level.layers p.own p.order _).covers i (next_depth u)
  exact ⟨j,h,pale u h⟩

theorem fringe_later (u : i ∈ Body p q \ Core p q) (v : i ∈ Body p r) :
    top r ≤ top q := by
  by_contra! h
  exact (mem_sdiff.mp u).2 ((core_hit (mem_sdiff.mp u).1 v h).2 v)

theorem fringe_unique (u : i ∈ Body p q \ Core p q) (v : i ∈ Body p r \ Core p r) :
    q = r :=
  same_slot (mem_sdiff.mp u).1 (mem_sdiff.mp v).1
    (fringe_later v (mem_sdiff.mp u).1)
    ((fringe_later u (mem_sdiff.mp v).1).trans (depth p q))

theorem resident_row (u : i ∈ Body p q) (w : i.val < Level.count x) : i ∈ Core p q := by
  have y : i ∈ black x (Body p q) := mem_filter.mpr ⟨u,w⟩
  rw [← same (depth p q) le_rfl] at y
  exact (mem_filter.mp y).1

end NR15.Tier.Fold
