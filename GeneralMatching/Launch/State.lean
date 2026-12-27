import GeneralMatching.Launch.PricesCode

/-!
探索を時刻ゼロに設定する。最初の予約は全辺を順に一回ずつ調べて作る。
以後の訪問に備え、両端点で分けた辺列を保存する。
-/
namespace GM.Launch
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

abbrev IndexData := (Atlas × Tags) × Indices
abbrev Tables := (Atlas × Tags) × Cards × Reals

def index (n : ℕ) (l : Listing) : IndexData :=
  let q := Owner.tags n l
  ((Owner.install n l q,q),parents n l)

def prepare (n : ℕ) (b : Files) (x : Finish.Situation) (a : IndexData) : Tables :=
  let c := mates n b a.1.1 x.2.2
  (a.1,cards n a.2 c x.1 x.2.1,amounts n a.2 x.1 x.2.1)

def roots (n : ℕ) (l : Listing) := rootIds n (parents n l) l

def startAt (u : Finish.Supply) (l : Listing) (h : Tables) : Context × State :=
  let n := u.1
  let m := u.2.1
  let w := u.2.2.1
  let b := u.2.2.2
  let pool := refill ((n,b),h) Alarm.blank (roots n l) (w.map Prod.fst)
  let site : Site := (h.1,h.2.1,Trie.table n l)
  (((n,m),b,divide n w),(0,site),(h.2.2,pool),reserve n m l)

def launch (z : Finish.Supply × Finish.Situation) : Context × State :=
  let a := index z.1.1 z.2.1
  let h := prepare z.1.1 z.1.2.2.2 z.2 a
  startAt z.1 z.2.1 h

variable {F : Tree} {K : Cycles} {G : Network} {n m d : ℕ} {w : GM.Edges}
  {b : Files} {x : Finish.Situation} {y : ℕ → ℝ} {l : Listing} {S : Nodes}

theorem all_edges (h : Catalog G.E (edgeValue G) w) : Touches G S (w.map Prod.fst) := by
  have a : Catalog G.E id (w.map Prod.fst) := h.map Prod.fst
  exact ⟨fun _ he => a.indices.2 ▸ List.mem_toFinset.mpr he,
    fun _ he no => (no (a.get he)).elim⟩

theorem roots_ok (o : Ordered F K l) (a : Design F G K) (sm : Peel.Short n F.I) :
    Catalog F.R id (roots n l) :=
  rootIds_ok o (parents_ok o a sm) sm

theorem launch_ok (g : Finish.Domain n m w b G) (h : Finish.Holds n G x d F K y) :
    let a := launch ((n,m,w,b),x)
    Resources a.1 G ∧ ∃ M, Good a.1 G d a.2 M := by
  have sm := h.small g
  have a := h.sound.toDesign
  have par := parents_ok h.order a sm
  obtain ⟨r,heavy,tag⟩ := compute_tags a h.order sm
  have st := Owner.install_ok a h.order sm heavy tag
  let t := Owner.install n x.1 (Owner.tags n x.1)
  let q := mates n b t x.2.2
  let s := color n q
  let u := prepare n b x (index n x.1)
  have e : EngineOK n F G K s y 0 (F.height y) 0 r b t u.1.2 u.2.1 u.2.2 := by
    refine ⟨⟨sm,st,tag,cards_ok h.order par sm h.price q⟩,a,g.small,g.data,?_⟩
    exact fun _ hv => (amounts_ok h.order par sm h.price).price (F.leaves_sub hv)
  have space : F.I ⊆ range (4*m) := by rw [g.size]; exact h.space
  have smV : Peel.Short n G.V := by rw [←a.leaves]; exact sm.sub F.leaves_sub
  refine ⟨⟨g.size,g.room,g.small,g.data,g.spans,divide_ok g.list smV⟩,
    ⟨F,K,s,y,0,r⟩,⟨⟨h.sound,legal a sm g.data st h.pairs⟩,e.toPrepared,
      Archive.initial h.order a g.size.symm space g.room⟩,
    F.height y,offset_zero _ _ _,e.amount,?_⟩
  exact e.from_start (roots_ok h.order a sm) (all_edges g.list)

end
end GM.Launch
