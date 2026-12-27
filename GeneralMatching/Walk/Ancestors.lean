import GeneralMatching.Walk.EncloseCode

/-! 実際のラベル表と所属表により二辺ずつ祖先へ進む。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section
variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}


abbrev Input := Context × State

def tips (E : Context) (X : State) (e : ℕ) : ℕ × ℕ :=
  let w := Search.load E.1.1 E.2.1 e
  let f := owner E.1.1 X.1.2.1.1
  (f w.1,f w.2.1)

def other (E : Context) (X : State) (i e : ℕ) :=
  let t := tips E X e
  t.1 + t.2 - i

def backStep (E : Context) (X : State) (i j : ℕ) : Slab :=
  let l := label E.1.1 X.1.2.2.1 j
  let e := l.1.getD 0
  (i,j,l.2.getD 0,e,other E X j e)

def readStep (x : Input × ℕ) : Option Slab :=
  (label x.1.1.1.1 x.1.2.1.2.2.1 x.2).2.elim none fun j =>
    some (backStep x.1.1 x.1.2 x.2 j)

def ancestors (E : Context) (X : State) (i j : ℕ) :=
  Search.find readStep E.1.1 (4*E.1.2) (E,X) i j

theorem Good.tips (h : Good E G d X M) (u : Resources E G) (he : e ∈ G.E) :
    Walk.tips E X e = (M.F.top (G.a e),M.F.top (G.b e)) := by
  obtain ⟨ha,hb⟩ := G.bounds e he
  rw [←h.scene.leaves] at ha hb
  simp only [Walk.tips,u.file.read he,info,h.ready.stamp.owner h.ready.sm ha,
    h.ready.stamp.owner h.ready.sm hb]

theorem Good.other (h : Good E G d X M) (u : Resources E G)
    (a : Arc (board M.F G M.y) i e j) : Walk.other E X i e = j := by
  have he := board_sub _ _ _ a.mem
  simp only [Walk.other,h.tips u he]
  exact Peel.other_eq a.edge

theorem Good.steers (h : Good E G d X M) (u : Resources E G) :
    Steers (board M.F G M.y) M.s (fun i => readStep ((E,X),i)) := by
  intro i hi
  obtain ⟨hi,outside⟩ := mem_light.mp hi
  simp only [StepsAt,readStep,h.ready.card.color hi]
  rcases outer_iff.mp outside with a|⟨j,a⟩
  · rw [a]; rfl
  obtain ⟨f,e,k,b⟩ := h.scene.legal.up i hi j a
  simp only [a,out,Option.elim,backStep,h.ready.card.color b.leave.left,b.label,
    Search.fork,Option.getD_some,h.other u b.leave]
  exact ⟨trivial,b⟩

theorem Good.length (h : Good E G d X M) {r : Result}
    (w : Hit (board M.F G M.y) M.s i j r) : Search.len r + 1 ≤ 2*2^E.1.1 := by
  have a := w.left.length h.scene.legal.toForest
  have b := w.right.length h.scene.legal.toForest
  have c : (board M.F G M.y).R.card ≤ 2^E.1.1 := (h.ready.sm.sub M.F.roots).card
  unfold Search.len; omega

end
end GM.Walk
