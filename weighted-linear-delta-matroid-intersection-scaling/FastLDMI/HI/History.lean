import FastLDMI.HI.Coverage

/-!
# Geometric invariants of archived interiors

The round of creation of a record is the current round minus the
accumulated lengths of the records containing it. It is unchanged by
both an insertion and a clock tick. Bound the levels at the moment
of creation and use that old labels never change their level.
-/
namespace FastLDMI.HI
open LDMI Finset Frozen Ledger
variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
    [Fintype T] [Field K] {B C : Board T I R K} {d : ℕ} {e a i x : V T I R}
    {H : Finset (V T I R)} {L : Ledger (V T I R)}
    {s t : LogItem (V T I R)} {j : R}

def date (L : Ledger (V T I R)) (d : ℕ) (H : Finset (V T I R)) :=
  (d : ℤ) - cover (cuts L) H

structure History (B : Board T I R K) (L : Ledger (V T I R)) (d : ℕ) : Prop
    extends Atlas B L where
  span : ∀ s ∈ L, ∀ j, splits s.zone j →
    2 * (B.level (tip j) : ℤ) < date L d s.zone ∧
    ∀ x ∈ s.zone, B.level (tip j) ≤ B.level x ∧
      (B.level x : ℤ) + B.level (tip j) ≤ date L d s.zone
  sealed : ∀ s ∈ L, ∀ j, tip j ∈ s.zone → ∀ x, Edge B.matrix (tip j) x →
    x ∈ s.zone ∨ x = bud j

theorem History.tick (h : History B L d) : History B (Ledger.tick L) (d+1) := by
  refine ⟨h.toAtlas.tick,?_,?_⟩
  · intro r m j p
    obtain ⟨s,n,rfl⟩ := List.mem_map.mp m
    have eq : date (Ledger.tick L) (d+1) (advance s).zone = date L d s.zone := by
      change ((d+1 : ℕ) : ℤ) - cover (cuts (Ledger.tick L)) s.zone = _
      rw [h.tick_zone n,date]
      omega
    rw [eq]; exact h.span s n j p
  intro r m
  obtain ⟨s,n,rfl⟩ := List.mem_map.mp m
  exact h.sealed s n

theorem History.contains (h : History B L d) (old : Canopy B d) (m : s ∈ L)
    (lab : x ∈ s.zone) : x ∈ B.assigned :=
  h.labelled old.toForest m lab

theorem Canopy.split_gate (h : Canopy B d) (he : e ∈ B.heads)
    (p : splits (B.zone e) j) : e = bud j := by
  obtain ⟨inside,outside⟩ := p
  have m := (h.auxiliary he).mpr (mem_of_mem_erase inside)
  exact by_contra fun ne => outside (mem_erase.mpr ⟨Ne.symm ne,m⟩)

namespace Event

variable [Fintype I] [Fintype R] (step : Event B d C H e a)
include step

theorem newborn (m : j ∈ C.used) (n : j ∉ B.used) : e = bud j := by
  cases step with
  | discover | tie =>
    exact congrArg bud ((mem_insert.mp m).resolve_right n).symm
  | merge => exact (n m).elim

variable (old : Canopy B d) (history : History B L d)
include old history

theorem age_new : date (add L H e) d (H.erase e) = d := by
  rw [date,cover_add,sub_eq_self]
  have no : ∀ s ∈ L, ¬ H.erase e ⊆ s.zone :=
    fun _ m => step.bigger old history.toAtlas m
  unfold cover Ledger.cuts
  rw [List.map_map]
  apply List.sum_eq_zero
  intro s hs
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hs
  exact if_neg (no _ ht)

theorem span_new (p : splits (H.erase e) j) :
    2 * (C.level (tip j) : ℤ) < date (add L H e) d (H.erase e) ∧
    ∀ x ∈ H.erase e, C.level (tip j) ≤ C.level x ∧
      (C.level x : ℤ) + C.level (tip j) ≤ date (add L H e) d (H.erase e) := by
  have now := step.canopy old
  have eq : C.zone e = H.erase e := by rw [Board.zone,step.claim.room old.toForest]
  have first := step.claim.enters
  have z := now.split_gate first (show splits (C.zone e) j by rwa [eq])
  have level : C.level (tip j) = C.level (C.parent e) := by rw [z,now.tips_equal j (z ▸ first)]
  rw [step.age_new old history,level,← eq]
  refine ⟨by exact_mod_cast (now.outer _ first).early,?_⟩
  intro i hi
  obtain ⟨a,b⟩ := mem_erase.mp hi
  obtain ⟨l,r⟩ := now.interior first b a
  exact ⟨l,by exact_mod_cast r⟩

theorem sealed_new (m : tip j ∈ H.erase e) (edge : Edge C.matrix (tip j) x) :
    x ∈ H.erase e ∨ x = bud j := by
  have live : j ∈ C.used := mem_tip.mp (step.claim.within (mem_of_mem_erase m))
  by_cases was : j ∈ B.used
  · have lab := (old.tips _ was).1
    have entry := old.member lab (by rintro ⟨t,h⟩; simp [tip,root] at h)
    obtain ⟨s,p,op,eq⟩ := history.active _ entry
    have z : s.zone = B.zone (B.owner (tip j)) := by rw [(history.current _ p op).2,eq]
    have inside : tip j ∈ s.zone := by
      rw [z]
      exact mem_erase.mpr ⟨B.label_ne lab entry,B.mem_block.mpr ⟨old.marked lab,rfl⟩⟩
    rw [Edge,step.tip_row was] at edge
    rcases history.sealed _ p _ inside _ edge with i|i
    · have inNew := (step.inclusion old history.toAtlas p).resolve_left
        (fun dis => disjoint_left.mp dis inside m)
      exact .inl (inNew.1 i)
    exact .inr i
  by_cases same : x = e
  · exact .inr (same.trans (step.newborn live was))
  exact .inl (mem_erase.mpr ⟨same,(step.install.tips _ live was).2.2 _ edge⟩)

theorem history_add : History C (add L H e) d := by
  refine ⟨step.archive old history.toAtlas,?_,?_⟩
  · intro r m j p
    rcases List.mem_cons.mp m with rfl|k
    · exact step.span_new old history p
    obtain ⟨s,n,rfl⟩ := List.mem_map.mp k
    have eq : date (add L H e) d (close H s).zone = date L d s.zone := by
      rw [date,cover_add]; rfl
    have lab := history.contains old n p.1
    rw [eq,step.advance.level _ lab]
    refine ⟨(history.span _ n _ p).1,?_⟩
    intro x hx
    rw [step.advance.level _ (history.contains old n hx)]
    exact (history.span _ n _ p).2 _ hx
  intro r m j inside x edge
  rcases List.mem_cons.mp m with rfl|k
  · exact step.sealed_new old history inside edge
  obtain ⟨s,n,rfl⟩ := List.mem_map.mp k
  have was := old.marked (history.contains old n inside)
  rw [Edge,step.tip_row (mem_tip.mp was)] at edge
  exact history.sealed _ n _ inside _ edge

end Event
end FastLDMI.HI
