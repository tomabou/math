import WLMI.ThreadBits.After

/-! # Checks on the return path include the value passed through the recursive call -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace WLMI.ThreadBits
open History LV Model Height
open Twin (tree draw Link Joint)
variable {K X Y Z D : Type} [Field K] [DecidableEq K]
  {C : Machine K} {I : Link X X} {J : Link Y Y} {H : Link Z Z}
  {p : Jet K X Y} {q : Jet K Y Z} {k t a b : ℕ} {x : V}

variable {E : Link D D} {u : X} {d : D} {f : D × Y → Y}

theorem JTrace.after (L : Laws C) (hp : Joint C.link I J p p)
    (A : Build K f a) (h : JTrace C k p (I.repr u))
    (ha : ∀ v : p.Space, C.safe k (tree A.program)
      (.prod (E.repr d) (J.repr (Flow.out p u v)))) :
    JTrace C k (Jet.after p A) (.left (.prod (I.repr u) (E.repr d))) := by
  intro ξ
  obtain ⟨v,hv⟩ := JTrace.value L hp u ξ
  apply L.sum
  · exact C.free rfl
  · intro y hy
    erw [C.out_fst] at hy
    change Sum.inl (α:=V) (β:=V) (.prod (I.repr u) (E.repr d)) = Sum.inl y at hy
    cases Sum.inl.inj hy
    apply Runs.use (.prod (E.repr d) (J.repr (Flow.out p u v)))
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
      · apply Runs.seq (y:=.prod (I.repr u) ((draw p.tape).load ξ))
        · apply Runs.plain; rfl; threadOut C; rfl
        · exact ⟨h ξ,hv⟩
    · exact ha v
  · intro _ _; exact C.free rfl

theorem JTrace.after_stop (L : Laws C) (A : Build K f a) (p : Jet K X Y) :
    JTrace C k (Jet.after p A) (.right x) := by
  intro ξ
  apply L.sum
  · exact C.free rfl
  · intro y hy
    erw [C.out_fst] at hy
    cases hy
  · intro _ _; exact C.free rfl

theorem JTrace.back (L : Laws C) (hp : Joint C.link I J p p)
    (g : Jet K (D × Y) Y) (h : JTrace C k p (I.repr u))
    (ha : ∀ v : p.Space, JTrace C k g (.prod (E.repr d) (J.repr (Flow.out p u v)))) :
    JTrace C k (Jet.back p g) (.left (.prod (I.repr u) (E.repr d))) := by
  intro ξ
  obtain ⟨v,hv⟩ := JTrace.value L hp u ξ.1
  apply L.sum
  · exact C.free rfl
  · intro y hy
    erw [C.out_fst] at hy
    change Sum.inl (α:=V) (β:=V) (.prod (I.repr u) (E.repr d)) = Sum.inl y at hy
    cases Sum.inl.inj hy
    apply Runs.use (.prod (.prod (E.repr d) (J.repr (Flow.out p u v))) ((draw g.tape).load ξ.2))
    · apply Runs.pair
      · apply Runs.pair
        · apply Runs.plain; rfl; threadOut C
        · apply Runs.seq (y:=.prod (I.repr u) ((draw p.tape).load ξ.1))
          · apply Runs.plain; rfl; threadOut C; rfl
          · exact ⟨h ξ.1,hv⟩
      · apply Runs.plain; rfl; threadOut C; rfl
    · exact ha v ξ.2
  · intro _ _; exact C.free rfl

theorem JTrace.back_stop (L : Laws C) (g : Jet K (D × Y) Y) (p : Jet K X Y) :
    JTrace C k (Jet.back p g) (.right x) := by
  intro ξ
  apply L.sum
  · exact C.free rfl
  · intro y hy
    erw [C.out_fst] at hy
    cases hy
  · intro _ _; exact C.free rfl

end WLMI.ThreadBits
