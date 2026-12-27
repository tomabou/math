import WLMI.ThreadBits.Jet

/-! # A sampled vector, a test and a terminal transformation -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 700000
namespace WLMI.ThreadBits
open History LV Model Height
open Twin (tree draw Link Joint)
variable {K X Y Z D : Type} [Field K] [DecidableEq K]
  {C : Machine K} {I : Link X X} {J : Link Y Y} {H : Link Z Z}
  {p : Jet K X Y} {q : Jet K Y Z} {k t a b : ℕ} {x : V}

theorem JTrace.post (L : Laws C) (hp : Joint C.link I J p p) {u : X}
    (h : JTrace C k p (I.repr u)) {f : Y → Z} (A : Build K f a)
    (ha : ∀ v : p.Space, C.safe k (tree A.program) (J.repr (Flow.out p u v))) :
    JTrace C k (p.applyB A) (I.repr u) := by
  intro ξ
  obtain ⟨v,hv⟩ := JTrace.value L hp u ξ
  exact Runs.use _ ⟨h ξ,hv⟩ (ha v)

theorem JTrace.exit {f : Y → Z} (A : Build K f a)
    (h : JTrace C k p x) (ha : PivotBits.TraceCheck.plain (tree A.program) = true) :
    JTrace C k (p.applyB A) x := fun ξ => C.seq (h ξ) (C.free ha)

theorem JTrace.plain {f : X → Y} (A : Build K f a)
    (h : C.safe k (tree A.program) x) :
    JTrace C k (Jet.plain A) x := by
  intro ξ
  apply C.seq (C.free rfl)
  erw [C.out_fst]; exact h

theorem JTrace.free (h : PivotBits.TraceCheck.plain (tree p.body) = true) :
    JTrace C k p x := fun _ => C.free h

theorem JTrace.randomize {n l : ℕ} {f : X × (Fin n → Flag.Word l) → Y}
    (A : Build K f t)
    (h : ∀ v, C.safe k (tree A.program)
      (.prod x ((Twin.vec (Fin n) (Twin.vec (Fin l) Twin.same)).repr (v : Fin n → Flag.Word l)))) :
    JTrace C k (Flag.randomize A) x := by
  intro ξ
  obtain ⟨v,hv⟩ := Setup.loaded (Twin.Proofs.WLMI.LV.bits l n) ξ
  change C.safe k _ (.prod x ((draw (LV.bits l n)).load ξ))
  rw [hv]
  exact h v

theorem JTrace.branch {p q : Jet K X Y} {f : X → Bool} (A : Build K f t)
    (h : C.safe k (tree A.program) x) (hp : JTrace C k p x) (hq : JTrace C k q x) :
    JTrace C k (Jet.branch A p q) x := by
  intro ξ
  apply C.branch
  · apply C.seq (C.free rfl)
    erw [C.out_fst]; exact h
  · apply Runs.use (.prod x ((draw p.tape).load ξ.1))
    · apply Runs.plain; rfl; threadOut C; rfl
    · exact hp ξ.1
  · apply Runs.use (.prod x ((draw q.tape).load ξ.2))
    · apply Runs.plain; rfl; threadOut C; rfl
    · exact hq ξ.2

end WLMI.ThreadBits
