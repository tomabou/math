import WLMI.BodyHeight.Frames

/-!
# Producing controlled factors in the actual interpreter

An operand certificate uses only the event sequence of its producer.
The other operand can depend on earlier loop iterations. Only its
own nonlinear operations need certificates.
-/
noncomputable section
namespace WLMI.BodyHeight
open History Twin WeightBits
variable {n u d m : ℕ} {w : Fin n → ℚ} {a b c : Twin.Tree} {o : Instruction}

theorem atom_events (o : Instruction) (x : V) :
    (observe (.atom o) x).events = [(o,x)] := by cases o <;> rfl

theorem atom_result (o : Instruction) (x : V) :
    (observe (.atom o) x).erase.eval.1 = o.apply x := by cases o <;> rfl

theorem pair_events (a b : Twin.Tree) (x : V) :
    (observe (.pair a b) x).events = (observe a x).events ++ (observe b x).events := by
  rw [observe,events_bind,events_bind]
  change _ ++ (_ ++ []) = _
  rw [List.append_nil]

theorem pair_result (a b : Twin.Tree) (x : V) :
    (observe (.pair a b) x).erase.eval.1 =
      .prod (observe a x).erase.eval.1 (observe b x).erase.eval.1 := by
  rw [observe,result_bind,result_bind]
  rfl

theorem Tame.last (h : Tame w u d c)
    (g : ∀ x L R, Controlled (Level w u (L ++ (observe c x).events ++ R) d)
      (o,(observe c x).erase.eval.1)) : Tame w u d (.seq c (.atom o)) := by
  intro x
  unfold Clean
  rw [observe,events_bind,atom_events]
  exact Segment.snoc (h x) (g x)

structure Factor (w : Fin n → ℚ) (u d : ℕ) (c : Twin.Tree) : Prop where
  tame : Tame w u d c
  result : ∀ x L R, Args (Level w u (L ++ (observe c x).events ++ R) d)
    (observe c x).erase.eval.1

theorem Factor.mono (h : Factor w u d c) (hd : d ≤ m) : Factor w u m c :=
  ⟨h.tame.mono hd, fun x L R => (h.result x L R).mono (fun _ hv => hv.mono hd)⟩

theorem Factor.pair (ha : Factor w u d a) (hb : Factor w u d b) :
    Factor w u d (.pair a b) := by
  refine ⟨ha.tame.pair hb.tame,?_⟩
  intro x L R
  rw [pair_events,pair_result]
  apply Args.prod
  · simpa only [List.append_assoc] using ha.result x L ((observe b x).events ++ R)
  · simpa only [List.append_assoc] using hb.result x (L ++ (observe a x).events) R

theorem Factor.step (h : Factor w u d c) (o : Instruction) :
    Factor w u (d+1) (.seq c (.atom o)) := by
  constructor
  · exact (h.tame.last (fun x L R => controlled (h.result x L R))).mono (Nat.le_succ _)
  · intro x L R
    rw [observe,result_bind,events_bind,atom_events,atom_result]
    apply Level.step
    · simpa only [List.append_assoc] using
        h.result x L ([(o,(observe c x).erase.eval.1)] ++ R)
    · simp

theorem Factor.knownL (ha : Factor w u d a) (hb : Tame w u d b)
    (ho : o = .rtimes ∨ o = .nmul) : Tame w u d (.seq (.pair a b) (.atom o)) := by
  apply (ha.tame.pair hb).last
  intro x L R
  rw [pair_events,pair_result]
  have h := ha.result x L ((observe b x).events ++ R)
  simp only [List.append_assoc] at h ⊢
  rcases ho with rfl|rfl
  · exact Or.inl (h.weight (Level.seed .zero))
  · exact Or.inl (h.natural (Level.seed (.nat 0 (Nat.zero_le _))))

theorem Factor.knownR (hb : Factor w u d b) (ha : Tame w u d a)
    (ho : o = .rtimes ∨ o = .nmul) : Tame w u d (.seq (.pair a b) (.atom o)) := by
  apply (ha.pair hb.tame).last
  intro x L R
  rw [pair_events,pair_result]
  have h := hb.result x (L ++ (observe a x).events) R
  simp only [List.append_assoc] at h ⊢
  rcases ho with rfl|rfl
  · exact Or.inr (h.weight (Level.seed .zero))
  · exact Or.inr (h.natural (Level.seed (.nat 0 (Nat.zero_le _))))

theorem Factor.divide (hb : Factor w u d b) (ha : Tame w u (d+1) a) :
    Tame w u (d+1) (.seq (.pair a (.seq b (.atom .rinv))) (.atom .rtimes)) :=
  (hb.step .rinv).knownR ha (.inl rfl)

theorem Factor.power (k : ℕ) : Factor w u 1 (powTree k) := by
  constructor
  · apply Tame.of_atoms
    induction k with
    | zero => exact fun _ _ => trivial
    | succ k ih =>
      exact ⟨ih,⟨⟨fun _ _ => trivial,fun _ _ => trivial⟩,fun _ _ => trivial⟩⟩
  · intro x L R
    rw [(BodyHeight.power (w:=w) (u:=u) x k).1]
    exact .real ((BodyHeight.power x k).2.embed L R)

theorem count_result {N : ℕ} (x : V) (m : ℕ) (hm : m ≤ N) (q : ℝ) :
    (Journal.countdown (n:=N) (countStep x) m hm (.real q)).erase.eval.1 =
      .real (q + m) := by
  induction m generalizing q with
  | zero => rw [Nat.cast_zero, add_zero]; rfl
  | succ m ih =>
    rw [show q+↑(m+1) = 1+q+(m:ℝ) by push_cast; ring]
    rw [Journal.countdown,Journal.erase_pay,Model.Log.eval_pay]
    simp only [Model.addCost,result_bind]
    have he : (countStep x (⟨m,hm⟩ : Fin N) (.real q)).erase.eval.1 = .real (1+q) := by rfl
    rw [he]
    exact ih (Nat.le_of_succ_le hm) (1+q)

theorem Factor.count (k : ℕ) : Factor w u 1 (countTree k) := by
  constructor
  · apply Tame.of_atoms
    exact ⟨fun _ _ => trivial,
      ⟨⟨fun _ _ => trivial,⟨fun _ _ => trivial,fun _ _ => trivial⟩⟩,fun _ _ => trivial⟩⟩
  · intro x L R
    have h : First w u [(.zero,x)] (.real 0) := Level.seed .zero
    have hg := countdown x k le_rfl 0 h
    have he := count_result x k le_rfl 0
    change Args _ (Journal.countdown (n:=k) (countStep x) k le_rfl (.real 0)).erase.eval.1
    rw [he]
    exact .real (hg.embed L R)

theorem Factor.literal (k : ℕ) (hk : k ≤ u) :
    Factor w u 0 (.seq (.atom (.index (k+1) k)) (.atom (.val (k+1)))) := by
  refine ⟨Tame.of_atoms ⟨fun _ _ => trivial,fun _ _ => trivial⟩,?_⟩
  intro x L R
  exact .nat (Seed.nat _ (hk.trans (le_max_right ..)))

end WLMI.BodyHeight
