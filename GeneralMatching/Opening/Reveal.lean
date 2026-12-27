import GeneralMatching.Opening.Change

/-! 二本の辺を分割前後の所属表で引き、閉路上の入口と出口を定める。 -/
namespace GM.Opening
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

def across (n : ℕ) (file : Files) (t : Atlas) (e j : ℕ) :=
  let w := Search.load n file e
  Owner.side n t w.1 w.2.1 j

abbrev Crossing := ℕ × ℕ × ℕ

def crossings (n : ℕ) (file : Files) (t t' : Atlas) (z e f : ℕ) : Crossing :=
  let k := across n file t e z
  let i := across n file t f z
  (i,across n file t' e k,across n file t' f i)

def itinerary (e f : ℕ) (x : Crossing) (p : Ports) : Draft :=
  (x.1,x.2.2,Search.P.arrange e x.2.2 f x.2.1 p)

def draft (E : Context) (X : State) (z : ℕ) (p : Ports) (t : Atlas) :=
  let q := label E.1.1 X.1.2.2.1 z
  let e := q.1.getD 0
  let f := q.2.getD 0
  itinerary e f (crossings E.1.1 E.2.1 X.1.2.1.1 t z e f) p

def applyPlan (E : Context) (X : State) (z : ℕ) (p : Ports) (t : Atlas) :=
  repaint E.1.1 X z p t (draft E X z p t)

def reveal (x : Context × State × ℕ) : Walk.Change :=
  let p := ringAt x.1.1.1 x.2.1.1.2.2.2 x.2.2
  applyPlan x.1 x.2.1 x.2.2 p (detach x.1.1.1 x.2.1 x.2.2 p)

variable {F : Tree} {G : Network} {K : Cycles} {s : Paint} {y g : ℕ → ℝ}
  {n i j k z e f a b d v : ℕ} {τ : ℝ} {h h' : Cards} {l : Patch}
  {E : Context} {X : State} {M : World} {p : Ports}

variable {file : Files} {t : Atlas} {r : ℕ → ℕ}

theorem across_eq (data : Records n G file) (stamp : Stamped n F r t)
    (sm : Peel.Short n F.I) (c : Design F G K) ⦃e : ℕ⦄ (he : e ∈ G.E) (j : ℕ) :
    across n file t e j = F.top (G.a e) + F.top (G.b e) - j := by
  obtain ⟨ha,hb⟩ := G.bounds e he
  rw [←c.leaves] at ha hb
  simp only [across,data.read he,info,Owner.side,stamp.owner sm ha,stamp.owner sm hb]

theorem reveal_ok (u : Resources E G) (h : Good E G d X M) (o : Unfold M.F M.y z)
    (inner : Inner M.s z) : ∃ N S, Shifted E G d X M (reveal (E,X,z)) N S := by
  obtain ⟨e,f,lab⟩ := inner_iff.mp inner
  obtain ⟨i,k,w⟩ := h.scene.legal.pair z o.root e f lab
  have c := h.scene.toDesign
  have he := board_sub _ _ _ w.leave.mem
  have hf := board_sub _ _ _ w.enter.mem
  have old := across_eq u.file h.ready.stamp h.ready.sm c
  have e0 : across E.1.1 E.2.1 X.1.2.1.1 e z = k := (old he z).trans w.leave.other
  have f0 : across E.1.1 E.2.1 X.1.2.1.1 f z = i := (old hf z).trans w.enter.symm.other
  have stamp : Stamped E.1.1 o.tree M.r (detach E.1.1 X z (M.K z)) :=
    h.ready.stamp.cut o c h.ready.tag (h.ready.sm.sub M.F.leaves_sub)
  have new := across_eq u.file stamp (h.ready.sm.sub o.keep.small) (c.restrict o.keep)
  simp only [reveal,h.history.table.at_node (M.F.roots o.root),applyPlan,draft,
    h.ready.card.color o.root,lab,Search.fork,Option.getD_some,crossings,e0,f0,itinerary]
  exact repaint_ok u h o w (new he k) (new hf i)

theorem reveal_count (E : Context) (X : State) (z : ℕ) :
    (reveal (E,X,z)).2.1.length = (ringAt E.1.1 X.1.2.2.2 z).length + 2 := by
  simp only [reveal,applyPlan,repaint,assemble,List.length_cons,verts_length]

end
end GM.Opening

