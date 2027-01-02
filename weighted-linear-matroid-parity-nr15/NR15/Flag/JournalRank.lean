import NR15.Flag.Journal

/-! The heavy order and price order are transported independently.
Neither the order used in a later stage nor the interval end is needed
to sort the two lists. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Journal
open NR53 NR15.Run Roster Finset Lane Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}
    {S : Finset D}

structure Census (x : Book F) where
  single : ∀ t < depth x, Set.InjOn (listAt x t).2 (range (listAt x t).1)
  locate : ∀ i t, live x i t → ∃ a < (listAt x t).1, (listAt x t).2 a = i
  pro : Set.InjOn (probes x).2 (range (probes x).1)
  rank : ℕ → ℕ → ℕ
  sorted : ∀ t < depth x, ∀ i j, i ≤ j → j < (listAt x t).1 →
    rank t ((listAt x t).2 i) ≤ rank t ((listAt x t).2 j)
  priority : ∀ t i j, live x i t → live x j t → live x i (t+1) → live x j (t+1) →
    rank t i ≤ rank t j → rank (t+1) i ≤ rank (t+1) j
  prices : ∀ t i j, live x i t → live x j t → live x i (t+1) → live x j (t+1) →
    wage x t i ≤ wage x t j → wage x (t+1) i ≤ wage x (t+1) j
  runs : ∀ t m e, (∀ i < m, live x (e i) t) →
    (∀ i j, i ≤ j → j < m → rank t (e i) ≤ rank t (e j)) →
    Lane.ordered (record x t).1 m (key x t ∘ e)

variable {x : Book F} (u : Census x)

theorem persists {Y : Type} [LE Y] {v : ℕ → ℕ → Y}
    (q : ∀ t i j, live x i t → live x j t → live x i (t+1) → live x j (t+1) →
      v t i ≤ v t j → v (t+1) i ≤ v (t+1) j)
    (p : liveSpan x i o w) (r : liveSpan x j o w) (d : t < w)
    (e : v o i ≤ v o j) : v (o+t) i ≤ v (o+t) j := by
  induction t with
  | zero => exact e
  | succ t ih =>
    exact q _ _ _ (p t (by omega)) (r t (by omega)) (p _ d) (r _ d) (ih (by omega))

include u
theorem locate (d : 0 < w) (h : kept x i w k) :
    ∃ j < (targets (x,w,k)).1, (targets (x,w,k)).2 j = i := by
  obtain ⟨a,b,rfl⟩ := u.locate _ _ (h.1 _ (begins d))
  exact brought b h

theorem single (e : o < depth x) (v : w*k = o) :
    Set.InjOn (targets (x,w,k)).2 (range (targets (x,w,k)).1) := by
  subst o
  exact inject (u.single _ e)

theorem coherent (w k : ℕ) : Replay.coherent (tray (x,w,k)) := by
  intro t (h : t < w) i a j b g
  have p : 0 < w := Nat.zero_lt_of_lt h
  rw [wageAt p,wageAt p,Nat.add_zero] at g
  rw [wageAt h,wageAt h]
  exact persists u.prices (surviving (listed a)) (surviving (listed b)) h g

theorem ranks (d : t < w) (v : i ≤ j) (b : j < (targets (x,w,k)).1) :
    u.rank (w*k+t) ((targets (x,w,k)).2 i) ≤ u.rank (w*k+t) ((targets (x,w,k)).2 j) := by
  have a := v.trans_lt b
  apply persists u.priority (surviving (listed a)) (surviving (listed b)) d
  have e : w*k < depth x := ((listed b).1 _ (begins (Nat.zero_lt_of_lt d))).1
  unfold targets at *
  rw [traces a,traces b]
  apply u.sorted _ e _ _ _ (true_at b).1
  rcases v.eq_or_lt with v|v
  · subst j; exact le_rfl
  exact (earlier v b).le

theorem order (d : t < w) :
    Lane.ordered (stage (tray (x,w,k)) t).1 (targets (x,w,k)).1 (arm (tray (x,w,k)) t) := by
  rw [recorded d]
  have eq : arm (tray (x,w,k)) t = key x (w*k+t) ∘ (targets (x,w,k)).2 :=
    funext fun _ => aimed d
  rw [eq]
  exact u.runs _ _ _ (fun i a => surviving (listed a) _ d) (fun _ _ => ranks u d)

end NR15.Flag.Journal
