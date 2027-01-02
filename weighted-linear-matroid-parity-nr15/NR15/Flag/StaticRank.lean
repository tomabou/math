import NR15.Flag.StaticBook

/-! A copy that remains ordinary keeps its relative order. Thus
restriction to an arbitrary dyadic lifespan does not increase the
number of row intervals in any stage. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Static
open NR53 NR15.Run Finset Dyad
variable {F : Type} [Field F] [DecidableEq F]
    {m n i j k l t L c p a b o w h r : ℕ}
    {δ : ℝ} {ι D : Type*} {T : ι → ℝ}


structure Census (x : Book F) where
  single : ∀ t < depth x, Set.InjOn (listAt x t).2 (range (listAt x t).1)
  pro : Set.InjOn (probes x).2 (range (probes x).1)
  rank : ℕ → ℕ → ℕ
  locate : ∀ t i, live x i t →
    rank t i < (listAt x t).1 ∧ (listAt x t).2 (rank t i) = i
  priority : ∀ t i j, live x i t → live x j t → live x i (t+1) → live x j (t+1) →
    rank t i < rank t j → rank (t+1) i < rank (t+1) j

variable {x : Book F} (u : Census x)

include u
theorem locate (d : 0 < w) (h : kept x i w k) :
    ∃ j < (targets (x,w,k)).1, (targets (x,w,k)).2 j = i := by
  obtain ⟨v,r⟩ := u.locate _ _ (h.1 _ (begins d))
  have p : kept x ((listAt x (w*k)).2 (u.rank (w*k) i)) w k := by rwa [r]
  obtain ⟨j,q,l⟩ := brought (z:=menu (x,w,k)) v p
  exact ⟨j,q,l.trans r⟩

theorem single (e : o < depth x) (v : w*k = o) :
    Set.InjOn (targets (x,w,k)).2 (range (targets (x,w,k)).1) := by
  subst o
  exact inject (u.single _ e)

theorem persists (p : liveSpan x i o w) (r : liveSpan x j o w) (d : t < w)
    (e : u.rank o i < u.rank o j) : u.rank (o+t) i < u.rank (o+t) j := by
  induction t with
  | zero => exact e
  | succ t ih =>
    exact u.priority _ _ _ (p t (by omega)) (r t (by omega)) (p _ d) (r _ d) (ih (by omega))

theorem initial (q : w*k < depth x) (d : 0 < w) (v : i < (targets (x,w,k)).1) :
    u.rank (w*k) ((targets (x,w,k)).2 i) = (positions (menu (x,w,k))).2 i := by
  have m := (surviving (listed (z:=(x,w,k)) v)) 0 d
  have r := u.locate _ _ m
  exact u.single _ q (mem_range.mpr r.1) (mem_range.mpr (true_at v).1)
    (r.2.trans (traces (z:=menu (x,w,k)) v))

end NR15.Flag.Static
