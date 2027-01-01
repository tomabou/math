import FastLDMI.Arms.Dag.Replay

/-! # Decision rule for the ordered two-column tests -/
open Finset
namespace FastLDMI.Arms.Dag

variable {I K : Type} [Fintype I] [LinearOrder I] [Field K]
    {M : I → Symbol I K} {ρ : I → K} {P Q : Script I K}
    {T : List (I × I)} {S : List (Script I K)}
    {tag : I × I} {m : List (Mark I K)} {v : Label I K}
    {l r : List (Label I K)} {L t w : Finset I} {a b : ℕ}

def FirstPair (M : I → Symbol I K) (ρ : I → K) (L : Finset I)
    (T : List (I × I)) (tag : I × I) :=
  ∃ p r, T = p ++ tag :: r ∧ ∀ u ∈ p, Refuted M ρ L u

theorem Running.leading (z : Running M ρ L T S)
    (e : Leading ρ v (Dag.publish T S)) (r : Replay M v.2.stack ∅ 0 w b) :
    FirstPair M ρ L T v.1 ∧
    Opt (view M ρ) L (view M ρ v.1.1) (view M ρ v.1.2) w ∧ b ≤ w.card := by
  induction T generalizing S with
  | nil => cases S <;> cases e
  | cons u T ih =>
    cases S with
    | nil => exact z.elim
    | cons P S =>
      rw [Dag.publish] at e
      rcases e.append with g|⟨l,h⟩
      · have f := (P.stackSize [] _ _ g.mem).1
        obtain ⟨_,_,y,q⟩ := Script.read g r
        cases q
        rw [f]
        exact ⟨⟨[],T,rfl,by simp⟩,z.1 _ _ y⟩
      obtain ⟨j,k⟩ := z.2 (Script.quiet.mp l)
      obtain ⟨⟨p,t,d,n⟩,q⟩ := ih k h
      exact ⟨⟨u :: p,t,by simp [d],fun a m =>
        (List.mem_cons.mp m).elim (fun y => y.symm ▸ j) (n _)⟩,q⟩

theorem Running.exhaust (z : Running M ρ L T S)
    (e : QuietList ρ (Dag.publish T S)) : ∀ u ∈ T, Refuted M ρ L u := by
  induction T generalizing S with
  | nil => simp
  | cons u T ih =>
    cases S with
    | nil => exact z.elim
    | cons P S =>
      rw [Dag.publish,quiet_append,Script.quiet] at e
      obtain ⟨a,b⟩ := z.2 e.1
      exact fun x m => (List.mem_cons.mp m).elim (fun h => h.symm ▸ a) (ih b e.2 x)

omit [Fintype I] in
theorem Replay.terminates (o : Ordered (view M 0)) (m : List (Mark I K))
    (t : Finset I) (a : ℕ) : ∃ w b, Replay M m t a w b := by
  induction m generalizing t a with
  | nil => exact ⟨_,_,.nil⟩
  | cons z m ih =>
    cases z with
    | add i =>
      obtain ⟨_,_,r⟩ := ih (insert i t) (a+1)
      exact ⟨_,_,.add r⟩
    | climb s x =>
      obtain ⟨u,g⟩ := Dag.climb o s (x.atRow 0)
      obtain ⟨_,_,r⟩ := ih (t ∪ u) (a+u.card)
      exact ⟨_,_,.climb g r⟩

end FastLDMI.Arms.Dag
