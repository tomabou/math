import FastLDMI.Scan.Reform
import FastLDMI.Scan.Collision

/-!
# Activating a previously unvisited star

First contacts are known even on the dormant stars. If any confirmed
row touches the hub, choose it as the passive coordinate. Otherwise
use the newly selected arm.
-/
open Matrix Finset
open scoped Matrix
namespace FastLDMI.Scan.State
open Star
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {D : Data V K} {M : Model D} {s : State V K} {i j k : V}

def keyOf (s : State V K) (D : Data V K) (i : V) :=
  if s.seen (D.hub i) then D.hub i else i
def kindOf (s : State V K) (D : Data V K) (i : V) :=
  if s.seen (D.hub i) then Kind.full else Kind.pin

namespace Valid
variable (h : s.Valid M)
include h

theorem off_eq (x : s.starts i) : s.tag j = s.tag i ↔ D.hub j = D.hub i := by
  refine ⟨fun q => ?_,h.star_tag⟩
  have o := (has_tag q).1.trans x.1
  rw [← h.shape.off o,← h.shape.off x.1,q]

theorem key_hub (i : V) : D.hub (s.keyOf D i) = D.hub i := by
  unfold keyOf
  split; exact h.facts.prop.fix i; rfl

theorem star_off (x : s.starts i) (e : D.hub j = D.hub i) :
    s.mode j = .off := (has_tag (h.star_tag e)).1.trans x.1

theorem outside_key (x : s.starts i) (e : D.hub j ≠ D.hub i) :
    s.tag j ≠ s.keyOf D i := by
  intro q
  have r : D.hub (s.tag j) = D.hub i := by rw [q,h.key_hub]
  exact e ((h.off_eq x).mp ((h.shape.fix j).symm.trans (h.star_tag r)))

theorem wake_tag (x : s.starts i) :
    (s.wake D i).tag j = (s.wake D i).tag k ↔ s.tag j = s.tag k := by
  change (if D.hub j = D.hub i then s.keyOf D i else s.tag j) =
    (if D.hub k = D.hub i then s.keyOf D i else s.tag k) ↔ _
  split <;> split
  · rename_i a b; exact iff_of_true rfl (h.star_tag (a.trans b.symm))
  · rename_i a b
    exact iff_of_false (Ne.symm (h.outside_key x b))
      (fun t => b ((h.off_eq x).mp (t.symm.trans (h.star_tag a))))
  · rename_i a b
    exact iff_of_false (h.outside_key x a)
      (fun t => a ((h.off_eq x).mp (t.trans (h.star_tag b))))
  · rfl

theorem new_hot (x : s.starts i) (z : s.seen (D.hub i) = true) : M.hot i := by
  by_contra cold
  have q := h.book.exists_at z
  have e : s.outside i (s.first (D.hub i)) := by
    cases y : s.first (D.hub i) with
    | none => trivial
    | some j =>
      rw [y,known_some] at q
      intro f
      exact (h.eligible q).active ((has_tag f).1.trans x.1)
  exact h.book.contact z (h.facts.freeze cold (h.external q (h.cold_out cold e)))

theorem new_pin (x : s.starts i) (z : s.seen (D.hub i) ≠ true) :
    i ≠ D.hub i ∧ s.row D (s.first i) (D.hub i) = 0 := by
  constructor
  · exact fun g => z ((congrArg s.seen g).symm.trans x.2)
  · by_contra bad
    exact z (h.book.recorded (h.book.exists_at x.2) bad)

theorem new_state (e : D.hub j = D.hub i) :
    (s.wake D i).tag j = s.keyOf D i ∧ (s.wake D i).mode j = s.kindOf D i := by
  simp [mode,wake,keyOf,kindOf,e]

theorem other_state (x : s.starts i) (e : D.hub j ≠ D.hub i) :
    (s.wake D i).tag j = s.tag j ∧ (s.wake D i).mode j = s.mode j := by
  have t := h.outside_key x e
  unfold keyOf at t
  simp [mode,wake,e,t]

theorem no_change (x : s.starts i) (e : s.active j) :
    (s.wake D i).tag j = s.tag j ∧ (s.wake D i).mode j = s.mode j :=
  h.other_state x (fun f => e (h.star_off x f))

theorem wake_live (x : s.starts i) (e : (s.wake D i).mode j = .off) : s.mode j = .off := by
  by_cases u : D.hub j = D.hub i
  · exact h.star_off x u
  · rwa [(h.other_state x u).2] at e

theorem wake (x : s.starts i) : (s.wake D i).Valid M := by
  let t := s.wake D i
  have r : s.Reform M t.tag t.kind := by
    refine ⟨fun e => (h.wake_tag x).mpr e,?_,?_,?_,?_,?_,
      fun e => h.linked ((h.wake_tag x).mp e),?_,?_,?_,?_⟩
    · intro j
      change (s.wake D i).tag ((s.wake D i).tag j) = (s.wake D i).tag j
      apply (h.wake_tag x).mpr
      by_cases e : D.hub j = D.hub i
      · rw [(h.new_state e).1]
        exact h.star_tag ((h.key_hub i).trans e.symm)
      · rw [(h.other_state x e).1,h.shape.fix]
    · intro j z
      change (s.wake D i).mode j = .off at z
      by_cases e : D.hub j = D.hub i
      · rw [(h.new_state e).2,kindOf] at z; split at z <;> contradiction
      · exact (h.other_state x e).1.trans (h.shape.off (h.wake_live x z))
    · intro j z
      change (s.wake D i).mode j = .pin at z
      change (s.wake D i).tag j ≠ _ ∧ s.row D (s.first ((s.wake D i).tag j)) _ = 0
      by_cases e : D.hub j = D.hub i
      · rw [(h.new_state e).2,kindOf] at z
        split at z
        · contradiction
        · rename_i n; rw [(h.new_state e).1,keyOf,if_neg n,e]; exact h.new_pin x n
      · rw [(h.other_state x e).2] at z
        rw [(h.other_state x e).1]; exact h.shape.pin z
    · intro j z
      change (s.wake D i).mode j = .pin at z
      by_cases e : D.hub j = D.hub i
      · rw [show t.tag j = s.keyOf D i from (h.new_state e).1,h.key_hub,e]
      · rw [(h.other_state x e).2] at z
        rw [show t.tag j = s.tag j from (h.other_state x e).1]; exact h.shape.alone z
    · intro j y
      exact (h.no_change x (show s.active j from by simp [active,y])).2.trans y
    · intro j z
      change (s.wake D i).mode j = .full at z
      by_cases e : D.hub j = D.hub i
      · rw [(h.new_state e).2,kindOf] at z
        split at z
        · rename_i q; exact h.facts.heat (h.facts.star e.symm) (h.new_hot x q)
        · contradiction
      · rw [(h.other_state x e).2] at z; exact h.live z
    · intro j z
      change (s.wake D i).mode j ≠ .off at z
      change s.seen ((s.wake D i).tag j) = true
      by_cases e : D.hub j = D.hub i
      · rw [(h.new_state e).1,keyOf]; split; assumption; exact x.2
      · rw [(h.other_state x e).2] at z
        rw [(h.other_state x e).1]; exact h.awake z
    · intro j z
      change (s.wake D i).free D j
      rw [free,(h.no_change x z.active).1,(h.no_change x z.active).2]
      exact z
    · intro j z
      change s.rank (s.first ((s.wake D i).tag j)) ≤ _
      rw [(h.no_change x z).1]; exact le_rfl
  exact h.reform r

theorem wake_fuel (x : s.starts i) : (s.wake D i).fuel < s.fuel := by
  let t := s.wake D i
  have g : t.groups ⊆ s.groups.image t.tag := by
    intro y hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨s.tag j,mem_image_of_mem _ (mem_univ j),(h.wake_tag x).mpr (h.shape.fix _)⟩
  have lt : t.asleep ⊂ s.asleep := by
    refine ⟨?_,?_⟩
    · intro j h'
      exact mem_filter.mpr ⟨mem_univ _,h.wake_live x (mem_filter.mp h').2⟩
    · intro bad
      have z := (mem_filter.mp (bad (show i ∈ s.asleep from mem_filter.mpr
        ⟨mem_univ _,x.1⟩))).2
      change (s.wake D i).mode i = .off at z
      rw [(h.new_state (i := i) rfl).2,kindOf] at z; split at z <;> contradiction
  exact fuel_shrink Subset.rfl lt.1 (le_trans (card_le_card g) card_image_le)
    (Or.inr (Or.inl lt))

end Valid
end FastLDMI.Scan.State
