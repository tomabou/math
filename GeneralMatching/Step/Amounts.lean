import GeneralMatching.Step.SolveCode

/-! 輸送価格から根の増加量と各節点の減少量を読み出し、減少を移す。 -/
namespace GM
open WM Finset Move Peel Marks
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {T N S A R E : Nodes} {n i j e D Q : ℕ}
  {u : Stage} {m : Market} {y : ℕ → ℝ} {t : ℕ → ℕ} {l : Listing} {w : GM.Edges}
  {c r z : ℕ → Money}


abbrev ShiftData := Bank × Bank
abbrev Movement := Bank × Bank × Bank

def solution (a : Twin.Result) := Twin.project (Twin.price a)

def raiseAt (n : ℕ) (p : Indices) (a : Twin.Result) (i : ℕ) : ℕ × Money :=
  (i,if existsAt n p i then 0 else solution a (auxId i))
def lowerAt (n : ℕ) (p : Indices) (a : Twin.Result) (i : ℕ) : ℕ × Money :=
  (i,solution a (priorId n p i) - solution a (varId i))

def shifts (n : ℕ) (p : Indices) (l : Listing) (a : Twin.Result) : ShiftData :=
  (build n (numbered l) (raiseAt n p a),build n (numbered l) (lowerAt n p a))

def subtractAt (n : ℕ) (v r : Bank) (i : ℕ) := (i,coin n v i-coin n r i)
def gaps (n : ℕ) (p : Indices) (l : Listing) (v r : Bank) :=
  heights n p l (build n (numbered l) (subtractAt n v r))

def slackAbove (n : ℕ) (p : Indices) (h : Bank) (i : ℕ) :=
  if existsAt n p i then coin n h (locate n p i) else 0

def distribute (n : ℕ) (p : Indices) (v sum h : Bank) (a : Named) : ℕ × Money :=
  let e := leftOver (coin n sum a.1) (slackAbove n p h a.1)
  (a.1,if fork a then min (coin n v a.1) e else e)

def decreases (n : ℕ) (p : Indices) (l : Listing) (v r : Bank) :=
  build n l (distribute n p v (totals n l r) (gaps n p l v r))

def changeAt (n : ℕ) (v b r : Bank) (i : ℕ) :=
  (i,coin n v i + (coin n b i - coin n r i))
def refresh (n : ℕ) (l : Listing) (v b r : Bank) :=
  build n (numbered l) (changeAt n v b r)

def normalize (n : ℕ) (p : Indices) (l : Listing) (v : Bank) (d : ShiftData) : Movement :=
  let r := decreases n p l v d.2
  (d.1,r,refresh n l v d.1 r)

def movement (n : ℕ) (p : Indices) (l : Listing) (a : Answered) :=
  normalize n p l a.1.1 (shifts n p l a.2)

structure Moved (n : ℕ) (F : Tree) (y b r : ℕ → Money) (x : Movement) : Prop where
  raise : RealizesAt n x.1 F.I (slice F.R b)
  lower : RealizesAt n x.2.1 F.I r
  after : RealizesAt n x.2.2 F.I (updated F y b r)

variable {s : Access} {p : Indices} {a : Twin.Result} {v b q h : Bank}
  {W : ℕ → Money}

theorem shifts_ok (ord : Ordered F K l) (par : IndexOf n p (F.I\F.R) F.parent)
    (sm : Short n F.I) (a : Twin.Result) :
    RealizesAt n (shifts n p l a).1 F.I (slice F.R (inc (solution a))) ∧
    RealizesAt n (shifts n p l a).2 F.I (dec F (solution a)) := by
  constructor
  · apply ord.keys.build sm
    intro i hi
    simp [raiseAt,par.test hi sm,slice,inc]
  · apply ord.keys.build sm
    intro i hi
    rw [lowerAt,id_eq,priorId_eq par sm hi]; rfl

theorem gaps_ok (ord : Ordered F K l) (par : IndexOf n p (F.I\F.R) F.parent)
    (sm : Short n F.I) (hv : RealizesAt n v F.I z) (hr : RealizesAt n q F.I r) :
    RealizesAt n (gaps n p l v q) F.I (F.height fun i => z i-r i) := by
  apply heights_ok ord par sm
  apply ord.keys.build sm
  intro i hi; rw [subtractAt,id_eq,hv.coin hi,hr.coin hi]

theorem slackAbove_ok (par : IndexOf n p (F.I\F.R) F.parent)
    (sm : Short n F.I) (hh : RealizesAt n h F.I (F.height fun i => z i-r i))
    (hi : i ∈ F.I) : slackAbove n p h i = gap F z r i := by
  simp only [slackAbove,par.test hi sm]
  by_cases ha : i ∈ F.R
  · rw [if_neg (not_not.mpr ha),gap_root _ _ ha]
  obtain ⟨hp,hc⟩ := Tree.up hi ha
  rw [if_pos ha,par.child hi ha,hh.coin hp,gap,prior_child _ hp hc]

theorem decreases_ok (d : Design F G K) (ord : Ordered F K l)
    (par : IndexOf n p (F.I\F.R) F.parent) (sm : Short n F.I)
    (hv : RealizesAt n v F.I z) (hr : RealizesAt n q F.I r) :
    RealizesAt n (decreases n p l v q) F.I (push F z r) := by
  have gh := gaps_ok ord par sm hv hr
  have tot := totals_ok ord d sm hr
  apply ord.list.build sm
  intro i hi
  have hf := fork_iff d hi
  simp only [named] at hf
  simp [distribute,named,tot.coin hi,hv.coin hi,slackAbove_ok par sm gh hi,
    hf,push,rest,Tree.mem_branch,hi]

theorem movement_ok (d : Design F G K) (ord : Ordered F K l)
    (par : IndexOf n p (F.I\F.R) F.parent) (sm : Short n F.I)
    (u : Answered) (hv : RealizesAt n u.1.1 F.I z) :
    Moved n F z (inc (solution u.2)) (push F z (dec F (solution u.2))) (movement n p l u) := by
  obtain ⟨hb,hr⟩ := shifts_ok ord par sm u.2
  have m := decreases_ok d ord par sm hv hr
  refine ⟨hb,m,?_⟩
  apply ord.keys.build sm
  intro i hi
  rw [changeAt,id_eq,hv.coin hi,hb.coin hi,m.coin hi]; rfl

end
end GM

