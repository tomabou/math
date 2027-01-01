import FastLDMI.HI.Raised

/-!
# Discovering a real pair

At an odd round a scan of an active c visits a previously unseen real
pair. The touching endpoint g becomes its upper endpoint. The lower
endpoint u has level one above c and mask toggling the new pair.
-/
namespace FastLDMI.HI
open LDMI Finset
open scoped symmDiff

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Fintype I] [Fintype R] [Field K]
    {B C : Board T I R K} {d : ℕ}
    {a b c e f g u v x y : V T I R} {H X Y : Finset (V T I R)}
    {i : I} {j : R}

def Board.issue (B : Board T I R K) (d : ℕ) (M : Mat (V T I R) K)
    (l : V T I R → ℕ) (m : V T I R → Finset I)
    (s : Finset I) (k : Finset R) (H A X Y : Finset (V T I R))
    (e a c f : V T I R) (p : V T I R → V T I R) : Board T I R K :=
  let mark := B.assigned ∪ H.erase e
  let q := place B.rank l d mark X Y c f p
  B.claim ⟨M,q,l,m⟩ k s H A e a

def Board.openSingle (B : Board T I R K) (d : ℕ) (i : I) (c g u : V T I R) :
    Board T I R K :=
  let l := fun x => if x = u then B.level c + 1 else B.level x
  let m := fun x => if x = u then B.mask c ∆ {i} else B.mask x
  B.issue d B.matrix l m (insert i B.seen) B.used {g,u} {u} {u} ∅ g c c u (fun _ => c)

def Board.openDouble (B : Board T I R K) (d : ℕ) (i : I) (j : R)
    (c g u : V T I R) : Board T I R K :=
  let X := ({g,u} : Finset (V T I R))
  let S := insert (bud j) (insert (tip j) X)
  let M := insertPair B.matrix X (bud j) (tip j) c g
  let l := fun x => if x = tip j then B.level c else
    if x ∈ X then B.level c + 1 else B.level x
  let m := fun x => if x = u then B.mask c ∆ {i} else
    if x = tip j then B.mask c else B.mask x
  B.issue d M l m (insert i B.seen) (insert j B.used)
    S {u} X {tip j} (bud j) c c u (fun _ => c)

structure Visit (B : Board T I R K) (d : ℕ) (i : I) (c g u : V T I R) : Prop where
  old : Forest B d
  small : ∀ x, B.rank x < Fintype.card (V T I R)
  live : c ∈ B.active
  unseen : i ∉ B.seen
  side : (g = fst i ∧ u = snd i) ∨ (g = snd i ∧ u = fst i)
  odd : d = 2 * B.level c + 1
  edge : Edge B.matrix c g
  before : ∀ j ∈ B.assigned, Edge B.matrix j g ∨ Edge B.matrix j u → B.rank c ≤ B.rank j

namespace Visit
variable (h : Visit B d i c g u)
include h

theorem ne : g ≠ u := by
  rcases h.side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [fst,snd]

theorem pair : ({g,u} : Finset (V T I R)) = slots ∅ {i} ∅ := by
  rcases h.side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> ext z <;>
    rcases z with _|((_|_)|(_|_)) <;> simp [fst,snd,slots]

theorem bare : Bare g {g,u} := by
  refine ⟨i,?_⟩
  rcases h.side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp
  simp [pair_comm]

theorem early : 2 * B.level c < d := by rw [h.odd]; omega

theorem fresh : Disjoint ({g,u} : Finset (V T I R)) B.known := by
  rw [h.pair,Board.known,slots_disjoint]
  simp [h.unseen]

theorem unused : Disjoint B.assigned ({g,u} : Finset (V T I R)) :=
  h.fresh.symm.mono_left h.old.marked

theorem off (m : x ∈ B.assigned) : x ≠ g ∧ x ≠ u := by
  have := disjoint_left.mp h.unused m
  simpa only [mem_insert,mem_singleton,not_or] using this

theorem cover (k : Finset R) :
    slots (univ : Finset T) (insert i B.seen) k = slots univ B.seen k ∪ {g,u} := by
  rw [h.pair,slots_union,union_empty,union_empty,union_singleton]

theorem silent : Closed B.matrix B.used {g,u} := by
  intro j hj _ x hx
  by_contra edge
  obtain ⟨a,b⟩ := h.old.tips _ hj
  exact disjoint_left.mp h.fresh hx
    (B.mem_block.mp (h.old.quiet _ a b _ edge)).1

theorem first (hx : x ∈ ({g,u} : Finset (V T I R))) (lab : y ∈ B.assigned)
    (touch : Edge B.matrix y x) : B.rank c ≤ B.rank y := by
  rcases mem_insert.mp hx with rfl|m
  · exact h.before _ lab (.inl touch)
  rw [mem_singleton.mp m] at touch
  exact h.before _ lab (.inr touch)

theorem not_tip (j : R) : tip j ∉ ({g,u} : Finset (V T I R)) := by simp [h.pair]
theorem not_bud (j : R) : bud j ∉ ({g,u} : Finset (V T I R)) := by simp [h.pair]

end Visit
end FastLDMI.HI
