import GeneralMatching.Step.ColorCode

/-! 四種類の制約を列挙する。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {p : Indices} {a : Bits} {b : Reals} {c r z : ℕ → Money}

open Twin

def floorAt (n : ℕ) (p : Indices) (i : ℕ) : Clause :=
  (4*i+1, plus (varId i),minus (priorId n p i),0)
def capAt (n : ℕ) (p : Indices) (v : Bank) (i : ℕ) : Clause :=
  (4*i+2,plus (priorId n p i),minus (varId i),ofLex (coin n v i))
def edgeAt (n : ℕ) (v : Bank) (e : GM.Edge) : Clause :=
  (4*number e+3,plus (varId (src e)),plus (varId (dst e)),ofLex (coin n v (number e)))

def constraints (n : ℕ) (s : Access) (l : Listing) (v : Colors) (w : GM.Edges) : Clauses :=
  s.2.2.2.map Move.nonneg ++ (numbered l).map (floorAt n s.1) ++
    (branchIds l).map (capAt n s.1 v.1) ++ w.map (edgeAt n v.2)

theorem Painted.edge {v : Colors} (h : Painted n F G c z v) (he : e ∈ outsideSet F G) :
    edgeAt n v.2 (edgeValue G e) = edgeRow G.toEnds (GM.slack F G.toEnds c z) e := by
  simp only [edgeAt,edgeValue,number,src,dst,h.slack.coin he]; rfl

theorem Painted.rows {v : Colors} {s : Access} (h : Painted n F G c z v)
    (d : Design F G K) (ord : Ordered F K l) (a : Tables n F N t s) (sm : Short n F.I)
    (wc : Catalog (outsideSet F G) (edgeValue G) w) :
    Rows F G c z (constraints n s l v w) := by
  refine ⟨_,_,_,_,a.roots.map Move.nonneg,?_,?_,wc.map_eq (fun _ he => h.edge he),rfl⟩
  · apply ord.keys.map_eq
    intro i hi
    rw [floorAt,id_eq,priorId_eq a.parent sm hi]; rfl
  · apply (branchIds_ok ord d).map_eq
    intro i hi
    have hm := F.branch_sub hi
    rw [capAt,id_eq,priorId_eq a.parent sm hm,h.price.coin hm]; rfl

end
end GM

namespace GM.P
open WM WM.Machine WM.Machine.Code
noncomputable section

def unlex : Code ℝ (fun x : Money => ofLex x) := arg
theorem unlex_time (x : Money) : unlex.time x = 1 := rfl

def plusLit : Code ℝ Twin.plus := arg.pair (.atom (.flag false))
def minusLit : Code ℝ Twin.minus := arg.pair (.atom (.flag true))

def nonneg : Code ℝ Move.nonneg :=
  let a := auxId.seq minusLit
  ((nat 4).binary arg .mulI).pair (a.pair (a.pair Directed.PairCode.zero))

def floorAt : Code ℝ (fun x : (ℕ × Indices) × ℕ => GM.floorAt x.1.1 x.1.2 x.2) :=
  let i := ((nat 4).binary arg.snd .mulI).binary (atom .oneI) .plusI
  let a := (arg.snd.seq varId).seq plusLit
  let b := ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd)).seq priorId).seq minusLit
  i.pair (a.pair (b.pair Directed.PairCode.zero))

def capAt : Code ℝ (fun x : (ℕ × Indices × Bank) × ℕ => GM.capAt x.1.1 x.1.2.1 x.1.2.2 x.2) :=
  let i := ((nat 4).binary arg.snd .mulI).binary (nat 2) .plusI
  let a := ((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq priorId).seq plusLit
  let b := (arg.snd.seq varId).seq minusLit
  let y := ((arg.fst.fst.pair (arg.fst.snd.snd.pair arg.snd)).seq coin).seq unlex
  i.pair (a.pair (b.pair y))

def edgeAt : Code ℝ (fun x : (ℕ × Bank) × GM.Edge => GM.edgeAt x.1.1 x.1.2 x.2) :=
  let i := ((nat 4).binary arg.snd.fst .mulI).binary (nat 3) .plusI
  let a := (arg.snd.snd.fst.seq varId).seq plusLit
  let b := (arg.snd.snd.snd.fst.seq varId).seq plusLit
  let y := ((arg.fst.fst.pair (arg.fst.snd.pair arg.snd.fst)).seq coin).seq unlex
  i.pair (a.pair (b.pair y))

theorem nonneg_time (i : ℕ) : nonneg.time i ≤ 120 := by
  have := auxId_time i
  unfold nonneg minusLit Directed.PairCode.zero; scalar_time; simp only [nat_time]; omega

theorem floorAt_time (n : ℕ) (p : Indices) (i : ℕ) :
    floorAt.time ((n,p),i) ≤ 302*n+280 := by
  have := varId_time i
  have := priorId_time n p i
  unfold floorAt plusLit minusLit Directed.PairCode.zero; scalar_time; simp only [nat_time]; omega

theorem capAt_time (n : ℕ) (p : Indices) (v : Bank) (i : ℕ) :
    capAt.time ((n,p,v),i) ≤ 453*n+350 := by
  have := varId_time i
  have := priorId_time n p i
  have := coin_time n v i
  unfold capAt plusLit minusLit; scalar_time; simp only [nat_time,unlex_time]; omega

theorem edgeAt_time (n : ℕ) (v : Bank) (e : GM.Edge) :
    edgeAt.time ((n,v),e) ≤ 151*n+250 := by
  have := varId_time e.2.1
  have := varId_time e.2.2.1
  have := coin_time n v e.1
  unfold edgeAt plusLit; scalar_time; simp only [nat_time,unlex_time]; omega


abbrev MatrixIn := ℕ × Access × Listing × Colors × GM.Edges
def rowA : Code ℝ (fun x : MatrixIn => x.2.1.2.2.2.map Move.nonneg) :=
  arg.snd.fst.snd.snd.snd.map (arg.snd.seq nonneg)
def rowB : Code ℝ (fun x : MatrixIn => (GM.numbered x.2.2.1).map (GM.floorAt x.1 x.2.1.1)) :=
  ((arg.fst.pair arg.snd.fst.fst).pair (arg.snd.snd.fst.seq numbered)).seq (each floorAt)
def rowC : Code ℝ (fun x : MatrixIn => (GM.branchIds x.2.2.1).map (GM.capAt x.1 x.2.1.1 x.2.2.2.1.1)) :=
  ((arg.fst.pair (arg.snd.fst.fst.pair arg.snd.snd.snd.fst.fst)).pair
    (arg.snd.snd.fst.seq branchIds)).seq (each capAt)
def rowD : Code ℝ (fun x : MatrixIn => x.2.2.2.2.map (GM.edgeAt x.1 x.2.2.2.1.2)) :=
  ((arg.fst.pair arg.snd.snd.snd.fst.snd).pair arg.snd.snd.snd.snd).seq (each edgeAt)
def constraints : Code ℝ (fun x : MatrixIn => GM.constraints x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2) :=
  ((rowA.append rowB).append rowC).append rowD

theorem rowA_time (x : MatrixIn) : rowA.time x ≤ 170*x.2.1.2.2.2.length+20 := by
  unfold rowA
  apply le_trans (map_le _ _ _ 126 ?_)
  · scalar_time; omega
  · intro i _; have := nonneg_time i; scalar_time; omega

theorem constraints_time (n : ℕ) (s : Access) (l : Listing) (v : Colors) (w : GM.Edges) :
    constraints.time (n,s,l,v,w) ≤ 290*s.2.2.2.length+(755*n+1100)*l.length+
      (151*n+305)*w.length+230 := by
  let x : MatrixIn := (n,s,l,v,w)
  have h := rowA_time x
  have := numbered_time l
  have := branchIds_time l
  have b := each_time floorAt (n,s.1) (GM.numbered l) (302*n+280) (fun _ _ => floorAt_time ..)
  have le : (GM.branchIds l).length ≤ l.length := by
    rw [GM.branchIds,GM.numbered,List.length_map]; exact List.length_filter_le ..
  have c := (each_time capAt (n,s.1,v.1) (GM.branchIds l) (453*n+350)
    (fun _ _ => capAt_time ..)).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _)
  have d := each_time edgeAt (n,v.2) w (151*n+250) (fun _ _ => edgeAt_time ..)
  have a := append_le rowA rowB x
  have t := append_le (rowA.append rowB) rowC x
  unfold constraints
  apply (append_le _ _ _).trans
  simp only [x,rowB,rowC,rowD,arg,fst,snd,time_seq,time_atom,time_pair,Op.steps,
    List.length_append,GM.numbered,List.length_map,Nat.add_mul,Nat.mul_assoc] at *
  omega

end
end GM.P

