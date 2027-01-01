import WLMI.ThreadBits.Laws
import WLMI.ThreadBits.Join

/-! # Composing the operand condition on the actual tapes of randomized routines -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace WLMI.ThreadBits
open History LV Model Height
open Twin (tree draw Link Joint)
variable {K X Y Z D : Type} [Field K] [DecidableEq K]
  {C : Machine K} {I : Link X X} {J : Link Y Y} {H : Link Z Z}
  {p : Jet K X Y} {q : Jet K Y Z} {k t a b : ℕ} {x : V}

def JTrace (C : Machine K) (k : ℕ) (p : Jet K X Y) (x : V) : Prop :=
  ∀ ξ : (draw p.tape).Space,
    C.safe k (tree p.body) (.prod x ((draw p.tape).load ξ))

theorem JTrace.mono (h : JTrace C k p x) (ht : k ≤ t) : JTrace C t p x :=
  fun ξ => C.mono (h ξ) ht

theorem JTrace.timed (L : Laws C) (h : JTrace C k p x) (t : ℕ) :
    ∀ ξ : (draw p.tape).Space,
      C.safe k (.alarm t (tree p.body)) (.prod x ((draw p.tape).load ξ)) :=
  fun ξ => L.alarm (h ξ) _

theorem JTrace.value (L : Laws C) (hp : Joint C.link I J p p) (u : X)
    (ξ : (draw p.tape).Space) :
    ∃ v : p.Space, C.out (tree p.body) (.prod (I.repr u) ((draw p.tape).load ξ)) =
      J.repr (Flow.out p u v) := by
  obtain ⟨v,hv⟩ := Setup.loaded hp.tape ξ
  rw [hv]
  exact ⟨v,L.run hp.body (u,v)⟩

theorem JTrace.link (L : Laws C) (hp : Joint C.link I J p p) {u : X}
    (h : JTrace C k p (I.repr u)) (g : ∀ v : p.Space, JTrace C k q (J.repr (Flow.out p u v))) :
    JTrace C k (p.link q) (I.repr u) := by
  intro ξ
  obtain ⟨v,hv⟩ := JTrace.value L hp u ξ.1
  apply Runs.use (.prod (J.repr (Flow.out p u v)) ((draw q.tape).load ξ.2))
  · apply Runs.pair
    · apply Runs.seq (y:=.prod (I.repr u) ((draw p.tape).load ξ.1))
      · apply Runs.plain; rfl; threadOut C; rfl
      · exact ⟨h ξ.1,hv⟩
    · apply Runs.plain; rfl; threadOut C; rfl
  · exact g v ξ.2

theorem JTrace.inputValue {f : X → Y} (A : Build K f a) {y : V}
    (ha : Runs C k (tree A.program) x y) (hq : JTrace C k q y) :
    JTrace C k (q.input A) x := by
  intro ξ
  apply Runs.use (.prod y ((draw q.tape).load ξ))
  · apply Runs.pair
    · apply Runs.seq (y:=x)
      · apply Runs.plain; rfl; threadOut C
      · exact ha
    · apply Runs.plain; rfl; threadOut C; rfl
  · exact hq ξ

theorem JTrace.input {f : X → Y} (A : Build K f a) (u : X)
    (hp : Twin.Program C.link I J A.program A.program)
    (ha : C.safe k (tree A.program) (I.repr u))
    (hq : JTrace C k q (J.repr (f u))) :
    JTrace C k (q.input A) (I.repr u) :=
  JTrace.inputValue A ⟨ha,C.repr (p:=A) hp u⟩ hq

theorem JTrace.carry (h : JTrace C k p x) : JTrace C k p.carry x :=
  fun ξ => C.pair (C.free rfl) (h ξ)

end WLMI.ThreadBits
