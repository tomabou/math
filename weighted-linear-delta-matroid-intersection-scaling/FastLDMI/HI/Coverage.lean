import FastLDMI.HI.Archive

/-!
# Counting the current interiors that contain a vertex or a set

The new charge of a live interior is exactly one. The same is true
for the sum over all live interiors covering any archived block.
-/
namespace FastLDMI.HI
open LDMI Finset Ledger

namespace Ledger
variable {U : Type} {L : Ledger U} {P : Finset U → Prop} [DecidablePred P]

def count (L : Ledger U) (P : Finset U → Prop) [DecidablePred P] : ℤ :=
  ((pulse L).map fun e => if P e.1 then (e.2 : ℤ) else 0).sum

theorem count_zero (none : ∀ s ∈ L, s.live = true → ¬ P s.zone) :
    count L P = 0 := by
  induction L with
  | nil => rfl
  | cons r l ih =>
    rw [List.forall_mem_cons] at none
    specialize ih none.2
    have n := none.1
    simp only [count,pulse,List.map_cons,List.sum_cons] at ih ⊢
    by_cases hr : r.live = true
    · rw [if_neg (n hr),ih,zero_add]
    rw [ih]; simp [hr]

theorem count_one (dis : (L.map LogItem.zone).Nodup)
    (one : ∃ s ∈ L, s.live = true ∧ P s.zone ∧
      ∀ t ∈ L, t.live = true → P t.zone → t.zone = s.zone) :
    count L P = 1 := by
  induction L with
  | nil => simp at one
  | cons r l ih =>
    rw [List.map_cons,List.nodup_cons] at dis
    obtain ⟨s,hs,a,k,only⟩ := one
    change (if P r.zone then ((if r.live then 1 else 0 : ℕ) : ℤ) else 0) +
      count l P = 1
    rcases List.mem_cons.mp hs with rfl|n
    · have z : count l P = 0 := by
        apply count_zero
        intro t ht openT hit
        exact dis.1 (List.mem_map.mpr ⟨t,ht,only _ (List.mem_cons_of_mem _ ht) openT hit⟩)
      simp [z,a,k]
    have no : r.live = true → ¬ P r.zone := by
      intro op hit
      exact dis.1 (List.mem_map.mpr ⟨s,n,(only _ List.mem_cons_self op hit).symm⟩)
    specialize ih dis.2 ⟨s,n,a,k,fun t m => only t (List.mem_cons_of_mem _ m)⟩
    rw [ih]
    by_cases hr : r.live = true
    · simp [no hr]
    simp [hr]

end Ledger

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] {B C : Board T I R K} {d : ℕ}
    {e i j : V T I R} {L : Ledger (V T I R)} {s t : LogItem (V T I R)}

namespace Atlas
variable (z : Atlas B L)
include z

theorem common (hs : s ∈ L) (ls : s.live = true) (is : i ∈ s.zone)
    (ht : t ∈ L) (lt : t.live = true) (it : i ∈ t.zone) : s.zone = t.zone := by
  have eq := (z.live_zone hs ls is).trans (z.live_zone ht lt it).symm
  exact ((z.current _ hs ls).2.trans (congrArg B.zone eq)).trans (z.current _ ht lt).2.symm

theorem tick_zone (m : s ∈ L) :
    cover (cuts (Ledger.tick L)) s.zone = cover (cuts L) s.zone + 1 := by
  rw [cover_tick]
  congr 1
  change Ledger.count L (fun Z => s.zone ⊆ Z) = 1
  obtain ⟨t,n,a,k⟩ := z.covering m
  obtain ⟨i,hi⟩ := z.nonempty m
  exact count_one z.distinct ⟨t,n,a,k,fun _ r l h => z.common r l (h hi) n a (k hi)⟩

theorem together_eq (he : e ∈ B.heads) (hi : i ∈ B.zone e) (hj : j ∈ B.zone e) :
    together (pulse L) i j = 1 := by
  obtain ⟨s,m,a,eq⟩ := z.active _ he
  have k : s.zone = B.zone e := by rw [(z.current _ m a).2,eq]
  rw [← k] at hi hj
  change Ledger.count L (fun Z => i ∈ Z ∧ j ∈ Z) = 1
  exact count_one z.distinct ⟨s,m,a,⟨hi,hj⟩,fun _ r l h => z.common r l h.1 m a hi⟩

theorem pulse_proper : ∀ u ∈ pulse L, ProperCut B.used u.1 := by
  intro u h
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp h
  exact z.proper s m

theorem cuts_proper : ∀ u ∈ cuts L, ProperCut B.used u.1 := by
  intro u h
  obtain ⟨s,m,rfl⟩ := List.mem_map.mp h
  exact z.proper s m

variable [Field K]

theorem together_zero (h : Forest B d) (n : i ∉ B.assigned) (j : V T I R) :
    together (pulse L) i j = 0 := by
  change Ledger.count L (fun Z => i ∈ Z ∧ j ∈ Z) = 0
  exact count_zero fun _ m _ t => n (z.labelled h m t.1)

theorem passive (h : Forest B d) (n : i ∉ B.assigned) : charge (pulse L) i = 0 := by
  change Ledger.count L (fun Z => i ∈ Z) = 0
  exact count_zero fun _ m _ t => n (z.labelled h m t)

end Atlas
end FastLDMI.HI
