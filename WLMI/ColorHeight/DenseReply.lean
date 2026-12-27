import WLMI.ColorHeight.DenseNote

/-! # Dense offer and reply with explicit input and rank heights -/
noncomputable section
namespace WLMI.ThreadBits.Dense
open WLMI.History WLMI.Height WLMI.Flag WLMI.BodyHeight
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {n m b j t k l : ℕ} {price : ℕ → ℕ}

abbrev written (n m l : ℕ) := Twin.pair (message C (n+m) l) (memo n)

theorem offer {T : Glass K (n+m) t} (ht : Ready C T price)
    (z : Message K (n+m) l) (v : Flag.Vec (Word l) (n+m))
    (ha : Table C.g z.2.1 b) (hs : Letters C.g (letter z.1) j) :
    C.safe (charge C price b j) (tree (Flag.offerCode (l:=l) (n:=n) (m:=m) T).program)
      (.prod ((message C (n+m) l).repr z) ((Start.words (n+m) l).repr v)) := by
  apply C.pair
  · exact C.free rfl
  apply C.pair
  · apply Runs.use (.prod ((family C (n+m)).repr z.2.1) (Start.field C (letter z.1 ∘ v)))
    · apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.seq (y:=.prod (Start.field C z.1) ((Start.words (n+m) l).repr v))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact Start.draw C z.1 v
    · exact (quotient C (n:=n) (m:=m) ht z.2.1 _ ha (hs.comp v)).check
  · exact C.free rfl

theorem power {X : Type} (I : Twin.Link X X) (p : X) (q : ℕ) :
    C.out (tree (Flag.powerOfTwo (K:=K) (X:=X) q).program) (I.repr p) = .real (2^q) := by
  rw [pow_tree,C.doublings]

theorem scale (L : Laws C) {X : Type} {f : X → ℝ} {d : ℕ} (p : Model.Build K f d)
    {x : V} {a : ℝ} (q : ℕ) (hq : q ≤ k) (hp : Runs C k (tree p.program) x (.real a)) :
    Runs C k (tree (Model.Build.rt (Flag.powerOfTwo q) p).program) x (.real (2^q*a)) := by
  refine ⟨L.scaled p q hq hp.check,?_⟩
  change C.out (.seq (.pair (tree (Flag.powerOfTwo (K:=K) (X:=X) q).program)
    (tree p.program)) (.atom .rtimes)) x = .real _
  rw [C.out_seq,C.out_pair,pow_tree,C.doublings,hp.value,C.out_atom (o:=.rtimes) rfl]
  rfl

theorem reply (L : Laws C) {T : Glass K (n+m) t} (ht : Ready C T price)
    (q e : ℕ) (z : Flag.Written K n m l) (v : Flag.Vec (Word l) m)
    (ha : Table C.g z.1.2.1 b) (hs : Letters C.g (letter z.1.1) j)
    (hc : charge C price b j ≤ k) (hq : q ≤ k) (he : e ≤ k) (hr : Ranks k z.2.2.1) :
    C.safe k (tree (Height.Local.dReplyCode (l:=l) (n:=n) (m:=m) T q e).program)
      (.prod ((written C n m l).repr z) ((Start.words m l).repr v)) := by
  let A := z.1.2.1
  let w := z.1.2.2.1
  let h := z.1.2.2.2.1
  let a := z.1.2.2.2.2
  let s := z.1.1
  apply Runs.use ((bundle C n m).repr (A,z.2,w,h,2^q*a,2^e*a,letter s ∘ v))
  · iterate 4
      apply Runs.pair
      · apply Runs.plain; rfl; threadOut C
        rfl
    apply Runs.pair
    · apply scale C L _ q hq
      apply Runs.plain; rfl; threadOut C
      rfl
    · apply Runs.pair
      · apply scale C L _ e he
        apply Runs.plain; rfl; threadOut C
        rfl
      · apply Runs.seq (y:=.prod (Start.field C s) ((Start.words m l).repr v))
        · apply Runs.plain; rfl; threadOut C
          rfl
        · exact Start.draw C s v
  · exact note C L ht A z.2 w h _ _ _ ha (hs.comp v) hc hr

end WLMI.ThreadBits.Dense
