import FastLDMI.Blocking.AttemptCost

/-! The postcondition of a single central comparison. -/

namespace FastLDMI.Blocking.Root
open MM

namespace Shape
variable {n : ℕ}
def Clear (K : Type) [Field K] (s : Shape n) (w : Board K s) (x y : Fin n) : Prop :=
  (s.flow K w.1).apart x y → w.2 x y = 0
end Shape

namespace Machine
variable {K : Type} [Field K] [DecidableEq K] {n M P : ℕ} {s : Shape n} {g : Seed}
  {u : Machine K s}

structure Tried (u : Machine K s) (i : Duo n) (x : Output K s) (P M : ℕ) : Prop where
  safe : x.value.1.Safe
  mono : u.groups ≤ x.value.1.groups
  no : x.value.2 = none → x.value.1.board = u.board ∧ x.value.1.twice = u.twice ∧
    s.Clear K u.board i.1 i.2
  yes : ∀ z, x.value.2 = some z → z.1 = i ∧ s.Can K u.board z ∧
    x.value.1.board = s.play K u.board z ∧ x.value.1.twice = u.twice + 2
  cost : x.cost + x.value.1.potential P + M*u.groups ≤
    u.potential P + M*x.value.1.groups + P

set_option maxHeartbeats 1500000 in
theorem tried (h : Thin g) (fee : Enough g K s M) (v : u.Safe)
    (p : 1000*(2*u.groups+3) ≤ P) (i : Duo n) : Tried u i (attempt g u i) P M := by
  have query := trial_spec v p i
  have eq : (Probe.joinCode (K := K)).val (u.top,i) = merge u.top i.1 i.2 :=
    Probe.joinCode_val _ _ _
  simp only [attempt,Term.run_eq,eq]
  split
  · next good =>
    obtain ⟨lx,ly,diff,edge⟩ := (test_val _ _ _ _).mp good
    split
    · next bad =>
      have dead := query.fail bad
      have upper := merge_sound v.upper ((v.deck.live _).mpr lx) ((v.deck.live _).mpr ly) dead
      refine ⟨⟨v.group,v.deck,v.skew,query.sound,upper,v.bound⟩,le_rfl,?_,by simp,?_⟩
      · intro _
        refine ⟨rfl,rfl,fun link => ?_⟩
        rw [Deck.reach_eq] at dead
        exact (dead link).elim
      · have cost := merged_le v p diff bad
        unfold control trial at cost
        simp only [recolour] at cost ⊢
        omega
    · next a found =>
      have r := commit_ok h v query.sound (query.path a found) edge
      refine ⟨r.safe,r.mono,by simp,?_,?_⟩
      · intro z hz
        cases hz
        exact ⟨rfl,r.enabled,r.played,r.count⟩
      · have cost := committed_le fee v p found r
        unfold control trial at cost
        simp only
        omega
  · next bad =>
    refine ⟨v,le_rfl,?_,by simp,?_⟩
    · intro _
      refine ⟨rfl,rfl,fun link => ?_⟩
      have a : u.deck.reach.apart i.1 i.2 := by rw [Deck.reach_eq]; exact link
      exact not_ne_iff.mp fun nz => bad ((test_val _ _ _ _).mpr
        ⟨(v.deck.live _).mp (u.deck.reach.left a),(v.deck.live _).mp (u.deck.reach.right a),
          v.upper a,nz⟩)
    · have ctl := test_le v p
      unfold control at ctl
      simp only
      omega

end Machine
end FastLDMI.Blocking.Root
