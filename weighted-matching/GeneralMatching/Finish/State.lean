import GeneralMatching.Restore.Code

/-! 最後の増加の反復には記録集合や印を渡す必要がない。 -/
namespace GM.Finish
open WM WM.Machine WM.Machine.Code Finset Search
noncomputable section

abbrev Situation := Listing × Reals × List ℕ
abbrev Supply := ℕ × ℕ × GM.Edges × Files
def extract (u : Stage) : Situation := (u.1,u.2.1,u.2.2.2.2.2)

structure Domain (n m : ℕ) (w : GM.Edges) (b : Files) (G : Network) : Prop where
  size : m = G.V.card
  vertices : G.V = range m
  room : 4*m ≤ 2^n
  small : Peel.Short n G.E
  list : Catalog G.E (edgeValue G) w
  data : Records n G b
  spans : ∃ M, Spans G M

structure Holds (n : ℕ) (G : Network) (x : Situation) (d : ℕ)
    (F : Tree) (K : Cycles) (y : ℕ → ℝ) : Prop where
  sound : Sound F G K y
  pairs : Search.Matching (board F G y) x.2.2 d
  space : F.I ⊆ range (4*G.V.card)
  order : Ordered F K x.1
  price : ∀ i ∈ F.I, Trie.price n x.2.1 i = y i

def Valid (n : ℕ) (G : Network) (x : Situation) (d : ℕ) :=
  ∃ F K y, Holds n G x d F K y

variable {G : Network} {F : Tree} {K : Cycles} {y : ℕ → ℝ}
  {J : Graph} {n a k d m Q : ℕ} {w : GM.Edges} {b : Files} {u : Stage} {x : Situation}

theorem domain (g : Limits J G w n Q) : Domain n J.n w (Search.record n w) G := by
  have le := g.size.nodes
  rw [g.v] at le
  exact ⟨g.v.symm,g.vertices,le_trans (by omega) g.size.capacity,g.size.fit,g.input,
    Search.record_ok g.input g.size.fit,g.perfect⟩

theorem Domain.bound (g : Domain n m w b G) : w.length ≤ 2^n :=
  g.list.bound g.small

theorem Holds.small (h : Holds n G x d F K y) (g : Domain n m w b G) : Peel.Short n F.I :=
  (Peel.Short.range (g.size ▸ g.room : 4*G.V.card ≤ 2^n)).sub h.space

theorem extract_spec (h : Tracks n G u k d a) : Valid n G (extract u) d := by
  obtain ⟨F,K,T,N,M,y,t,c,rfl,_⟩ := h
  refine ⟨F,K,y,base_sound c.base,?_,c.space.trans (range_mono (by omega)),c.order,c.price⟩
  obtain ⟨A,hA,p,s,r⟩ := c.pairs
  exact ⟨A,hA,p,fun e he => mem_board.mpr ⟨c.base.validR (s e he),c.base.tight e (s e he)⟩,r⟩

theorem complete (g : Domain n m w b G) (h : Valid n G x 0) :
    Minimum G (Restore.materialize n b x.1 x.2.2) ∧
    Restore.P.materialize.time ((n,b),x.1,x.2.2) ≤ 32000*square n*2^n := by
  obtain ⟨F,K,y,t⟩ := h
  exact ⟨Restore.materialize_spec t.sound t.pairs (t.small g) g.data t.order,
    Restore.P.cost t.sound t.pairs (t.small g) t.order⟩

structure Augmenter where
  run : Supply × Situation → Situation
  code : Code ℝ run
  fee : ℕ → ℕ
  growth : ∀ p : Near.Plan, Growth.Bound p.D p.degree fee
  spec : ∀ {G : Network} {n m d : ℕ} {w : GM.Edges} {b : Files} {x : Situation},
    Domain n m w b G → Valid n G x d → 0 < d →
    2 ≤ d ∧ Valid n G (run ((n,m,w,b),x)) (d-2) ∧ code.time ((n,m,w,b),x) ≤ fee n

end
end GM.Finish

