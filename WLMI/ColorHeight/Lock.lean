import WLMI.NumberHeight.Vary

/-! # Slot search including rejected assignments -/
noncomputable section
namespace WLMI.ColorHeight
open Design Design.Expr Weave Filter Function Finset
open scoped Classical
variable {X Y : Ty} {e : Expr X Y} {test : Expr (X ⊗ₜ Y) .bit}
  {R : ∀ p, X.here p → Y.here p → Prop}

theorem Controlled.seek (he : Controlled e) (ht : Controlled test) (a : Design.Name) :
    Controlled (e.seek a test) := by
  unfold Expr.seek Expr.seekStep
  dsimp only
  refine he.loop ?_ (NumberHeight.Linear.ite _ .previous ?_)
  case refine_2 =>
    refine NumberHeight.Linear.from_fresh
      (v:=.seq (.pair (.atom .snd) (.atom .fst)) (e.vary a))
      (.seq (.pair (.atom trivial) (.atom trivial)) (he.vary a).tame) ?_
    intros; rfl
  have hprev : Controlled (.seq (.atom (X:=X ⊗ₜ .nat ⊗ₜ Y) .snd) (.atom .snd)) :=
    Controlled.seq (.atom trivial) (.atom trivial)
  refine Controlled.ite ?_ hprev (Controlled.seq ?_ (he.vary a))
  · exact Controlled.seq (Controlled.pair (.atom trivial) hprev) ht
  · exact Controlled.pair (Controlled.seq (.atom trivial) (.atom trivial)) (.atom trivial)

theorem Controlled.sweep (he : Controlled e) (ht : Controlled test) (h : Certifies test R) (A : Finset Name) :
    ∃ f : Expr X Y, Controlled f ∧ ∀ p : Site, ∀ (s : Fin p.N → p.K) (w v : Name → ℕ) x,
      (∀ a ∈ A, v a < p.N) →
      (∀ a ∈ e.names, a ∉ A → v a = w a) →
      R p x (e.eval p.pos s v x) → R p x (f.eval p.pos s w x) := by
  induction A using Finset.induction_on with
  | empty =>
    refine ⟨e,he,fun p s w v x _ hv hv' => ?_⟩
    rwa [←same_eval e p.pos s (a:=v) (b:=w) (fun a ha => hv a ha (by simp))]
  | @insert i A _ ih =>
    obtain ⟨f,cf,hf⟩ := ih
    refine ⟨f.seek i test,cf.seek ht i,?_⟩
    intro p s w v x hl hv he
    apply (h p s w x _).mp
    apply seek_ok p.pos s w i f test x (v i) (hl i (by simp))
    apply (h p s w x _).mpr
    refine hf p s _ v x (fun a ha => hl a (mem_insert_of_mem ha)) ?_ he
    intro a ha u
    by_cases g : a = i
    · subst a; simp
    · rw [update_of_ne g]
      exact hv _ ha (by simp [g,u])

theorem Controlled.lock (he : Controlled e) (ht : Controlled test) (h : Certifies test R) :
    ∃ f : Expr X Y, Controlled f ∧ ∀ p : Site, ∀ (s : Fin p.N → p.K) (w : Name → ℕ) (x : X.here p) (t : ℕ),
      R p x (e.atHeight p.pos s t x) → R p x (f.eval p.pos s w x) := by
  obtain ⟨f,cf,hf⟩ := he.sweep ht h e.names
  refine ⟨f,cf,fun p s w x t he => hf p s w (assign p.N t) x ?_ ?_ he⟩
  · intro a _
    exact (min_le_right ..).trans_lt (Nat.sub_lt p.pos (by decide))
  · exact fun a ha e => (e ha).elim

end WLMI.ColorHeight
