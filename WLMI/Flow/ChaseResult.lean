import WLMI.Flow.ChaseLive

/-! # The replay command pays for just the prefix that it consumes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Layer Flow Model Model.Build
open WLMI.Flag (partition untag tag)
variable {K X Y : Type} [Field K] [DecidableEq K] {n d L T h t a b k : ℕ}
variable (R : Buffer.Store K ℕ n (100*(h+1)*n) (100*(h+1)))
    (C : Buffer.Store K ℕ (n+n) (100*(h+1)*(n+n)) (100*(h+1)))

namespace Live

def lbCode : Build K (fun z : Arg R C =>
    lb R C z.1.1.1 z.1.2.1 z.2 z.1.1.2) (2000*(h+1)) := by
  apply Build.limit
  · unfold lb
    apply Build.branch
    · scalar
    · refine' (casesO (K:=K) (p:=fun z : Arg R C => z.1.1.2.2.2)
        (f:=fun z => z.1.1.2)
        (g:=fun z a => atTop R C z.1.1.1 z.1.2.1 z.2 z.1.1.2 a) _ _ (topCode R C)).equal _
      rotate_left 2
      · scalar
      · scalar
      · intro z; cases z.1.1.2.2.2 <;> rfl
    · apply Build.cond
      · scalar
      · scalar
      · apply pair
        · apply pair
          · scalar
          · apply pair
            · scalar
            · apply setCode C <;> scalar
        · scalar
  · omega

def rtCode : Build K (fun z : In R C × Fin n =>
    rt R C z.1.2.1 z.2 z.1.1.2) (500*(h+1)) := by
  apply Build.limit
  · unfold rt
    apply Build.cond
    · scalar
    · scalar; exact atom .emptyList
    · apply pair
      · apply pair
        · apply setCode R <;> scalar
        · scalar
      · scalar
  · omega

def updateCode : Build K (fun z : In R C => updateOne R C z.1 z.2) (2200*(h+1)) := by
  apply Build.limit
  · unfold updateOne
    apply pair (atom .fst).proj₁
    apply (casesS (p:=fun z : In R C => z.2.2)
      (f:=fun z i => rt R C z.2.1 i z.1.2)
      (g:=fun z e => lb R C z.1.1 z.2.1 e z.1.2)
      (atom .snd).proj₂ (rtCode R C) (lbCode R C)).equal
    intro z; cases z.2.2 <;> rfl
  · omega

abbrev Input (n : ℕ) := Info n × Move n × List (Tok (Node n))

def prepCode : Build K (fun z : Input n => (z.2.2,z.1,encode R C z.2.1)) (600*(n+1)*(h+1)) :=
  (pair (atom .snd).proj₂ (pair (atom .fst)
    ((atom .snd).proj₁.seq (encodeCode R C)))).limit (by ring_nf; omega)

def foldCode : Meter K (fun z : List (Tok (Node n)) × Info n × State R C =>
    z.1.foldl (updateOne R C) z.2) (fun z => 6+z.1.length*(2+(7+2200*(h+1))+3)) :=
  Meter.unwind (f:=fun s a => s.foldl (updateOne R C) a)
    (h:=fun t _ z => updateOne R C z t) (fun _ => rfl) (fun _ _ _ => rfl)
    ((pair (atom .snd).proj₂ (atom .fst)).seq (updateCode R C))

def replayCode : Meter K (fun z : Input n => replay z.1 z.2.1 z.2.2)
    (fun z => 3000*(n+z.2.2.length+1)*(h+1)) := by
  refine ((((prepCode R C).meter.seq (foldCode R C)).seq
    ((atom .snd).seq (decodeCode R C)).meter).equal ?_).weaken ?_
  · intro z; rw [fold_ok,decode_ok]; rfl
  · intro z; ring_nf; omega

end Live
end WLMI.Chase
end

/-! # Ordered list of free rows -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Layer Flow Model Model.Build
open WLMI.Flag (partition untag tag)
variable {K X Y : Type} [Field K] [DecidableEq K] {n d L T h t a b k : ℕ}

open WLMI.Ordering
variable {Z : Type} {m : ℕ}

def collect {g : X → Fin m → Y} {P : X → Y → Bool} {f : X → Y → Z}
    (u : Build K (fun z : X × Fin m => g z.1 z.2) a)
    (v : Build K (fun z : X × Y => P z.1 z.2) b)
    (w : Build K (fun z : X × Y => f z.1 z.2) k) :
    Build K (fun x => (((List.finRange m).map (g x)).filter (P x)).map (f x))
      (10 + m*(a+b+k+100)) := by
  let i := fun x r l => if P x (g x r) then f x (g x r)::l else l
  let ins : Build K (fun z : X × Y × List Z =>
      if P z.1 z.2.1 then f z.1 z.2.1::z.2.2 else z.2.2) (b+k+50) := by
    let y := pair (atom (K:=K) (.fst (X:=X) (Y:=Y × List Z))) (atom .snd).proj₁
    exact (branch (y.seq v) (push (y.seq w) (atom .snd).proj₂) (atom .snd).proj₂).limit (by omega)
  apply Build.limit
  · apply (Build.fold (g:=i) (atom .emptyList)
      ((pair (atom .fst) (pair ((pair (atom .fst) (atom .snd).proj₁).seq u)
        (atom .snd).proj₂)).seq ins)).equal
    intro x; generalize List.finRange m = l
    induction l with
    | nil => rfl
    | cons e s ih => cases hp : P x (g x e) <;> simp [i,hp,ih]
  · ring_nf; omega

def predicate (L : ℕ) (z : Lab n (n+n) × Height n) (i : Fin n) :=
  decide (z.1 i = none) && decide (L ≤ z.2 i)

variable (K : Type) [Field K] [DecidableEq K] (hn : 0 < n) (L : ℕ)
abbrev RootIn (n : ℕ) := Lab n (n+n) × Height n

def indices (z : RootIn n) := sort (byRank (K:=K)) hn (fun _ => 0,z.2)
def rows (z : RootIn n) :=
  ((List.finRange n).map (indices K hn z)).filter (predicate L z)

theorem rows_ok (z : RootIn n) : Roots z.1 L z.2 (rows K hn L z) := by
  have k : Bijective (indices K hn z) := bijective _ _ _
  refine ⟨((List.nodup_finRange n).map k.1).filter _,?_,?_⟩
  · apply List.Pairwise.filter
    apply (List.pairwise_lt_finRange n).map
    intro i j hij
    have e := sorted (byRank (K:=K)) hn ((fun _ => 0),z.2) hij.le
    exact ((rank_le.mp e).resolve_left (lt_irrefl _)).2
  · intro i
    have ha : i ∈ (List.finRange n).map (indices K hn z) := by
      obtain ⟨j,hj⟩ := k.2 i
      exact List.mem_map.mpr ⟨j,List.mem_finRange _,hj⟩
    simp [rows,ha,predicate]

def rowsCode : Build K (fun z : RootIn n => (rows K hn L z).map row)
    (3000*(n+1)*(levels n+1)) := by
  apply Build.limit
  · apply Build.seq (f:=fun z : RootIn n => (z,indices K hn z))
      (g:=fun z => (((List.finRange n).map z.2).filter (predicate L z.1)).map row)
    · apply pair (atom .copy)
      unfold indices
      apply Build.seq (q:=sortCode byRank hn) (f:=fun z : RootIn n => ((fun _ : Fin n => (0:ℝ)),z.2))
      exact pair (table (atom .zero)) (atom .snd)
    · apply collect (X:=RootIn n × (Fin n → Fin n)) (P:=fun z => predicate L z.1) (g:=Prod.snd) (f:=fun _ => row)
      · scalar
      · unfold predicate; chrom; exact natural L
      · exact Build.left (atom .snd)
  · norm_num; ring_nf; omega

end WLMI.Chase
end

/-! # Building the search snapshot -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Layer Flow Model Model.Build
open WLMI.Flag (partition untag tag)
variable {K X Y : Type} [Field K] [DecidableEq K] {n d L T h t a b k : ℕ}
variable {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a₀ b₀ : Height n} {c₀ : Height (n+n)}
  {U : Type} {ε ρ δ N l j : ℕ}
  {G : Node n → List (Node n)} {seed : LV.Bits N l → U}

abbrev Board (n : ℕ) := Portal.Header n × Info n

def header (S : Pair K n (n+n)) (x y : Wt n) (a b : Height n)
    (c : Height (n+n)) (p : Wt (n+n)) : Portal.Header n :=
  (Portal.labels S,(x,y),(a,b,c),p)

def board (S : Pair K n (n+n)) (x y : Wt n) (a b : Height n)
    (c : Height (n+n)) (p q : Wt (n+n)) (L : ℕ) : Board n :=
  (header S x y a b c p,info S L y q b c)

abbrev Prep (n : ℕ) := Portal.Header n × Wt (n+n)

def usable (L : ℕ) (z : Prep n) (e : Fin (n+n)) : Bool :=
  decide (L ≤ z.1.c e) && decide (z.1.y (slot e) = z.2 e) && decide (L ≤ z.1.b (slot e))

def toBoard (L : ℕ) (z : Prep n) : Board n :=
  (z.1,usable L z,fun e => if usable L z e then
    (z.1.labs.2 (slot e)).bind (locate z.1.labs.1) else none)

theorem prepared (S : Pair K n (n+n)) (x y : Wt n) (a b : Height n)
    (c : Height (n+n)) (p q : Wt (n+n)) (L : ℕ) :
    toBoard L (header S x y a b c p,q) = board S x y a b c p q L := by
  let z := (header S x y a b c p,q)
  have he : usable L z = (fun e => decide (viable L y q b c e)) := by
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [usable,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
    rfl
  change toBoard L z = _
  unfold toBoard board info
  rw [he]
  simp only [home,decide_eq_true_eq]; rfl

def usableCode (L : ℕ) : Build K (@usable n L) (1+(n+n)*400) := by
  apply Build.limit
  · unfold usable Portal.Header.y Portal.Header.c Portal.Header.b slot
    apply table
    chrom <;> exact natural L
  · apply Nat.add_le_add_left; apply Nat.mul_le_mul_left; omega

abbrev Mid (n : ℕ) := Portal.Header n × (Fin (n+n) → Bool) × Lab (n+n) n

def finalCode : Build K (fun z : Mid n => (z.1,z.2.1,fun e =>
    if z.2.1 e then (z.1.labs.2 (slot e)).bind z.2.2 else none)) (100+(n+n)*400) := by
  apply Build.limit
  · unfold Portal.Header.labs slot
    apply pair (atom .fst)
    apply pair (atom .snd).proj₁
    apply table; apply Build.branch
    · scalar
    · apply Conga.bindO (f:=fun z : Mid n × Fin (n+n) => z.1.2.2) <;> chrom
    · exact atom .nil
  · norm_num; ring_nf; omega

def toBoardCode (L : ℕ) (hn : 0 < n) (hh : n+n ≤ 2^h) :
    Build K (@toBoard n L) (5000*(n+1)*(h+1)) := by
  apply Build.limit
  · apply Build.seq (q:=finalCode)
      (f:=fun z : Prep n => (z.1,usable L z,locate z.1.labs.1))
    exact pair (atom .fst) (pair (usableCode L)
      ((atom .fst).proj₁.proj₁.seq (Scatter.code (Buffer.balanced h (by omega) hh))))
  · unfold Scatter.cost; ring_nf; omega

def source (z : Board n) : Node n → Option (Fin n) := Sum.elim Option.some z.2.2
def sink (z : Board n) : Node n → Bool := Sum.elim (fun _ => false)
  (fun e => z.2.1 e && decide (z.1.labs.2 (slot e) = none))

theorem source_ok (v : Node n) :
    source (board S x y a₀ b₀ c₀ p q L) v = home S L y q b₀ c₀ v := by cases v <;> rfl

theorem sink_ok (v : Node n) :
    sink (board S x y a₀ b₀ c₀ p q L) v = decide (v ∈ goal S L y q b₀ c₀) := by
  apply Bool.eq_iff_iff.mpr
  rcases v with i|e
  · simp [sink]
  · rw [decide_eq_true_eq,show Sum.inr e = col e from rfl,col_wins]
    simp only [sink,col,Sum.elim_inr,Bool.and_eq_true,decide_eq_true_eq]
    change decide (viable L y q b₀ c₀ e) = true ∧ _ ↔ _
    rw [decide_eq_true_eq]; rfl

def sourceCode : Build K (fun z : Board n × Node n => source z.1 z.2) 100 := by
  apply Build.limit
  · refine' (casesS (K:=K) (p:=fun z : Board n × Node n => z.2)
      (f:=fun _ i => Option.some i) (g:=fun z e => z.1.2.2 e) _ _ _).equal _
    rotate_left 3
    · scalar
    · scalar
    · scalar
    · intro z; cases z.2 <;> rfl
  · decide

def sinkCode : Build K (fun z : Board n × Node n => sink z.1 z.2) 200 := by
  apply Build.limit
  · refine' (casesS (K:=K) (p:=fun z : Board n × Node n => z.2)
      (f:=fun _ _ => false)
      (g:=fun z e => z.1.2.1 e && decide (z.1.1.1.2 (untag e).1 = none)) _ _ _).equal _
    rotate_left 3
    · scalar
    · chrom
    · chrom
    · intro z; cases z.2 <;> rfl
  · decide

end WLMI.Chase
end

/-! # A complete search command from a pipeline implementation -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Layer Flow Model Model.Build
open WLMI.Flag (partition untag tag)
variable {K X Y : Type} [Field K] [DecidableEq K] {n d L T h t a b k : ℕ}
variable {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a₀ b₀ : Height n} {c₀ : Height (n+n)}
  {U : Type} {ε ρ δ N l j : ℕ}
  {G : Node n → List (Node n)} {seed : LV.Bits N l → U}

open WLMI.Ordering LV

structure Handler (K U : Type) [Field K] [DecidableEq K] (n h ε j : ℕ) where
  hn : 0 < n
  hh : n+n ≤ 2^h
  cheap : 400 ≤ ε
  image : U → Board n
  read : Build K image 100
  pipeline : Line K U (Node n) ε j

namespace Handler
variable (m : Handler K U n h ε j)

def site : Site K U (Node n) ε :=
  ⟨fun z => sink (m.image z.1) z.2,
    ((pair ((atom .fst).seq m.read) (atom .snd)).seq sinkCode).limit (by have := m.cheap; omega)⟩

def init (z : U) : RootIn n := ((m.image z).1.1.1,(m.image z).1.a)
def start (z : U) := (rows K m.hn L (m.init z)).map row

def beginCode (L : ℕ) : Build K (m.start (L:=L))
    (4000*(n+1)*(h+1)) := by
  apply Build.limit
  · exact (m.read.seq (pair (atom .fst).proj₁.proj₁
      (atom .fst).proj₂.proj₂.proj₁.proj₁)).seq (rowsCode K m.hn L)
  · have he : levels n ≤ h := Nat.clog_le_of_le_pow (by have := m.hh; omega)
    exact (show _ ≤ 4000*(n+1)*(levels n+1) by ring_nf; omega).trans (by gcongr)

def firstNode : Build K (fun _ : U => (row ⟨0,m.hn⟩ : Node n)) 10 :=
  (Build.left (atom (.index _))).limit (by decide)

def pipelineCmd := Top.pipeline m.site m.pipeline m.firstNode

def state (z : U × ℕ) : Info n × Move n :=
  ((m.image z.1).2,(m.image z.1).1.2.2.1,z.2,none)

def stateCode : Build K m.state 500 := by
  apply Build.limit
  · unfold state
    apply pair
    · exact ((atom .fst).seq m.read).proj₂
    · exact pair ((atom .fst).seq m.read).proj₁.proj₂.proj₂.proj₁ (pair (atom .snd) (atom .nil))
  · decide

def traceIn (L : ℕ) (z : U × ℕ) := (z.1,m.start (L:=L) z.1)
def result (L : ℕ) (z : U × ℕ) := m.pipelineCmd.run (m.traceIn L z)
def traceMeter (L : ℕ) : Meter K (fun z => (m.result L z).1)
    (fun z => 10 + 4000*(n+1)*(h+1)+(m.result L z).2) :=
  (((pair (atom .fst) ((atom .fst).seq (m.beginCode L))).meter).seq
    (exactMeter m.pipelineCmd)).weaken fun _ => by unfold result traceIn; omega

def search (L : ℕ) (z : U × ℕ) :=
  replay (m.state z).1 (m.state z).2 (m.result L z).1
def searchTime (L : ℕ) (z : U × ℕ) :=
  5000*(n+1)*(h+1)+(m.result L z).2 + 3000*(n+(m.result L z).1.length+1)*(h+1)

def code (L : ℕ) : Meter K (m.search L) (m.searchTime L) := by
  let R := Buffer.balanced (K:=K) (X:=ℕ) h m.hn (by have := m.hh; omega)
  let C := Buffer.balanced (K:=K) (X:=ℕ) h (show 0 < n+n by have := m.hn; omega) m.hh
  let b : Build K (fun z : (Info n × Move n) × List (Tok (Node n)) =>
      (z.1.1,z.1.2,z.2)) 50 := by apply Build.limit; scalar; decide
  apply ((((m.stateCode.meter.pair (m.traceMeter L)).seq b.meter).seq
    (Live.replayCode R C))).weaken
  intro z; unfold searchTime; ring_nf; omega

end Handler

def size (n : ℕ) := Fintype.card (Node n)

theorem size_eq (n : ℕ) : size n = n+(n+n) := by simp [size,Node]

def charge (n h ε ρ b j k : ℕ) :=
  5000*(n+1)*(h+1) + (Top.expense (size n) ε j + Top.unit ρ j * (2*k+b)) +
    3000*(n+2*k+1)*(h+1)

end WLMI.Chase
end

/-! # Cost and correctness on a deterministic reference trace -/
noncomputable section
set_option linter.unusedSectionVars false
namespace WLMI.Chase
open Function Layer Flow Model Model.Build
open WLMI.Flag (partition untag tag)
variable {K X Y : Type} [Field K] [DecidableEq K] {n d L T h t a b k : ℕ}
variable {S : Pair K n (n+n)} {D : Tab K n (n+n)}
  {x y : Wt n} {p q : Wt (n+n)} {a₀ b₀ : Height n} {c₀ : Height (n+n)}
  {U : Type} {ε ρ δ N l j : ℕ}
  {G : Node n → List (Node n)} {seed : LV.Bits N l → U}

open LV Finset

theorem Handler.ok (m : Handler K U n h ε j)
    (gs : Graph G S x y p q L b₀ c₀)
    (hr : Running D (partition K n) p q L T (work S x y ((a₀,b₀,c₀),d,none)))
    (hs : S.2.1 = partition K n)
    (im : ∀ w, m.image (seed w) = board S x y a₀ b₀ c₀ p q L)
    (sound : Sound m.pipeline seed G univ b ρ δ (Flow.limit (size n) j)) :
    ∃ t z, Trip S x y p q L T ((a₀,b₀,c₀),d,none) t z ∧
      Likely (fun w =>
        (((m.code L).program.run (seed w,d)).1 = z ∧
         ((m.code L).program.run (seed w,d)).2 ≤ charge n h ε ρ b j t))
        (Top.risk (size n) δ j) := by
  let r := rows K m.hn L (S.1.2,a₀)
  have kr : Roots S.1.2 L a₀ r := rows_ok K m.hn L (S.1.2,a₀)
  have ho : m.site.At seed (goal S L y q b₀ c₀) := by
    intro w i; change sink (m.image (seed w)) i = _
    rw [im,sink_ok]
  obtain ⟨s,k,ls⟩ := Top.pipeline_ok m.firstNode sound ho
    (kr.nodup.map (f:=row) (fun _ _ e => Sum.inl.inj e))
  obtain ⟨t,g,ht⟩ := correct gs kr hr hs k
  refine ⟨t,_,g,ls.map ?_⟩
  intro w hw
  obtain ⟨v,c⟩ := (m.code L).spec (seed w,d)
  have tr : m.traceIn L (seed w,d) = (seed w,r.map row) := by
    unfold Handler.traceIn Handler.start Handler.init; rw [im]; rfl
  have rr : (m.result L (seed w,d)).1 = s := by rw [Handler.result,tr]; exact hw.1
  refine ⟨v.trans ?_,c.trans ?_⟩
  · unfold Handler.search Handler.state; rw [im,rr]; rfl
  · unfold Handler.searchTime charge
    rw [rr]
    have cp : (m.result L (seed w,d)).2 ≤ Top.expense (size n) ε j +
        Top.unit ρ j * (s.length+b) := by rw [Handler.result,tr]; exact hw.2
    exact (Nat.add_le_add_right (Nat.add_le_add_left cp _) _).trans (by gcongr)

end WLMI.Chase
end
