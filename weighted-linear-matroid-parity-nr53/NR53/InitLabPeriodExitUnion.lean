import NR53.InitLabPeriodExitSight
import NR53.InitLabPeriodPath
import NR53.RefillUntil

/-! Track a cell in a partial postorder scan by its pointer and exact distance from the current head. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Matrix Finset Front Phys Wedge Refill
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d o b r p T cap : ℕ}
  {α β : Spin.Structure (Fin n)} {γ : Fin n → Bool}
  {i j k : Fin n} {x : Refill.File F} {L A B : Set (Fin n)}
namespace Bound
namespace Sight
variable {y z : Fin n → Refill.Cell F}

def pin (h : Refill.Cell F) (d : ℕ) :=
  if d = 0 then h.1 else (h.2.2.2.2 (h.2.2.2.1 - d)).2.1

def onLevel (y : Fin n → Refill.Cell F) (d : ℕ) (j : Fin n) :=
  {i : Fin n | d ≤ (y i).2.2.2.1 ∧ pin (y i) d = j.val}

structure Readable (y : Fin n → Refill.Cell F) (L : Set (Fin n)) : Prop where
  localPin : ∀ i ∈ L, ∀ d ≤ (y i).2.2.2.1, ∃ j ∈ L, pin (y i) d = j.val

def Reached (y : Fin n → Refill.Cell F) (L : Set (Fin n)) (γ : Fin n → Bool)
    (cap : ℕ) (i : Fin n) (T : ℕ) : Prop :=
  ∃ d j, j ∈ L ∧ i ∈ onLevel y d j ∧ pathLength (y i).2.2 d ≤ T ∧
    (Bands.rows γ (L ∩ onLevel y d j)).card ≤ cap

structure RecordedPaths (y : Fin n → Refill.Cell F) (α : Spin.Structure (Fin n)) : Prop
    extends Readable y α.zone where
  trace : ∀ {γ cap i T}, Sight γ cap i α T → Reached y α.zone γ cap i T

theorem Readable.here (u : Readable y L) (h : i ∈ L) (b : (Bands.rows γ L).card ≤ cap) :
    Reached y L γ cap i T := by
  obtain ⟨j,v,e⟩ := u.localPin i h 0 (Nat.zero_le _)
  exact ⟨0,j,v,⟨Nat.zero_le _,e⟩,by simp,(card_le_card (Bands.rows_sub Set.inter_subset_left)).trans b⟩

theorem Readable.in_block (u : Readable y L) (h : i ∈ L) (g : i ∈ onLevel y d j) :
    j ∈ L := by
  obtain ⟨j',v,e⟩ := u.localPin i h d g.1
  exact (show j' = j from Fin.ext (e.symm.trans g.2)) ▸ v

theorem RecordedPaths.copy (w : RecordedPaths y α) (e : ∀ i ∈ α.zone, z i = y i) :
    RecordedPaths z α := by
  refine ⟨⟨fun i h => by rw [e _ h]; exact w.localPin i h⟩,?_⟩
  intro γ cap i T q
  obtain ⟨d,j,m,⟨h,f⟩,l,a⟩ := w.trace q
  refine ⟨d,j,m,?_,?_,(card_le_card (Bands.rows_sub ?_)).trans a⟩
  · unfold onLevel
    simpa only [Set.mem_ofPred_eq,e i q.mem] using And.intro h f
  · rw [e i q.mem]
    exact l
  intro k h
  refine ⟨h.1,?_⟩
  change d ≤ (y k).2.2.2.1 ∧ pin (y k) d = j.val
  rw [← e _ h.1]
  exact h.2

/-! The dimensions of a witnessed cell do not grow when disjoint sets of roots are merged. -/
theorem Reached.enlarge (h : Reached y L γ cap i T)
    (z : L ⊆ A) (w : ∀ j ∈ L, ∀ d, A ∩ onLevel y d j ⊆ L) :
    Reached y A γ cap i T := by
  obtain ⟨d,j,m,q,l,a⟩ := h
  exact ⟨d,j,z m,q,l,(card_le_card (Bands.rows_sub (Set.subset_inter (w j m d)
    Set.inter_subset_right))).trans a⟩

theorem Readable.union (a : Readable y A) (b : Readable y B) : Readable y (A ∪ B) := by
  constructor
  intro i h d l
  rcases h with h|h
  · obtain ⟨j,z,t⟩ := a.localPin i h d l
    exact ⟨j,Or.inl z,t⟩
  obtain ⟨j,z,t⟩ := b.localPin i h d l
  exact ⟨j,Or.inr z,t⟩

theorem RecordedPaths.merge (a : RecordedPaths y α) (b : RecordedPaths y β)
    (dis : Disjoint α.zone β.zone) : RecordedPaths y (.merge α β) := by
  have t := a.toReadable.union b.toReadable
  refine ⟨t,?_⟩
  intro γ cap i T q
  cases q with
  | here h l => exact t.here h l
  | left p =>
    apply (a.trace p).enlarge Set.subset_union_left
    rintro j z d k ⟨h,v⟩
    exact h.resolve_right (fun h => Set.disjoint_left.mp dis z (b.in_block h v))
  | right p =>
    apply (b.trace p).enlarge Set.subset_union_right
    rintro j z d k ⟨h,v⟩
    exact h.resolve_left (fun h => Set.disjoint_left.mp dis (a.in_block h v) z)

theorem RecordedPaths.pair (h : ∀ i ∈ ({j,k} : Set (Fin n)),
    (y i).1 = j.val ∧ (y i).2.2.2.1 = 0) :
    RecordedPaths y (.pair j k) := by
  have t : Readable y ({j,k} : Set (Fin n)) := by
    constructor
    intro i a d l
    obtain ⟨p,q⟩ := h i a
    rw [q] at l
    exact ⟨j,by simp,by rw [Nat.eq_zero_of_le_zero l];exact p⟩
  refine ⟨t,?_⟩
  intro γ cap i T q
  cases q with
  | here h b => exact t.here h b

theorem RecordedPaths.void (y : Fin n → Refill.Cell F) : RecordedPaths y .void :=
  ⟨⟨fun _ h => h.elim⟩,fun h => h.mem.elim⟩

end Sight
end Bound

end NR53.Branched.Rescan.Period
