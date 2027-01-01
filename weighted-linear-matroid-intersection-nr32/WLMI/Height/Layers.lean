import WLMI.Height.Dispatch

/-! # The opening, plotting and closing stages on arbitrary random tapes -/
noncomputable section
namespace WLMI.Height.Origin
open WLMI.Gauss WLMI.Flag WLMI.Skin WLMI.Model WLMI.Model.Build WLMI.LV WLMI.Height.Flow

variable {K : Type} [Field K] [DecidableEq K] {n m l R t a b c u J j k g D : ℕ}
    {P : Policy} (O : Origin K l R)

def dRound (x : Flag.Round K n l) := O.dIn x.1
def dNew (x : Flag.New K n l) := O.dRound x.1 ∧ O.dOut x.2.2
def dFrames (x : Flag.Both K n) := O.dOut x.1.1 ∧ O.dOut x.2.1
def dOpen (p : Flag.Begin K n l) := Maps p.carry O.dRound O.dNew
def dClose (q : Jet K (Flag.New K n l) (Flag.Ending K n l)) :=
  Maps q O.dNew (Next O.dRound O.dFrames)

def wRound (x : Split.Round K n R l) := O.wIn x.1
def wNew (x : Split.New K n R l) := O.wRound x.1 ∧ O.wOut x.2.2
def wKept (x : Split.Kept K n R l) := x.1 = O.s ∧ O.wOut x.2.1
def wFrames (x : Split.Both K n R l) := O.wKept x.1 ∧ O.wKept x.2
def wPending (x : Split.Pending K n R l) := O.wNew x.1
def wPlot (T : Split.Tools K n R l P k J g t b) := Maps T.plot O.wNew O.wPending

theorem dOffered {x : Flag.Pending K n l} (hx : O.dNew x.1) : O.dIn (Flag.offerTo x) :=
  ⟨hx.1.1,hx.2⟩

theorem wOffered {x : Split.Pending K n R l} (hx : O.wPending x) : O.wIn (Split.offerTo x) :=
  ⟨hx.1.1,hx.2⟩

theorem wSaved {x : Split.Pending K n R l} (hx : O.wPending x) (P : Policy) (d : Memo n) :
    O.wKept (Split.last P x d).1 := ⟨hx.1.1,hx.2⟩

theorem dFinish (T : Glass K n t) (P : Policy) (p : Flag.Call K n l)
    {q : Flag.Return K n l} (hq : O.dCut q) :
    Maps (Flag.finish T P p q) (fun x => O.dNew x.1) (Next O.dRound O.dFrames) := by
  apply Maps.branch
  · intro x _ v
    rw [post]
    trivial
  · intro x hx v
    have hy := hq _ (O.dOffered (x:=x) hx) v
    erw [post,carry,input]
    exact ⟨⟨hx.1.1,hy⟩,hx.2,hy⟩

theorem wOpen (T : Split.Tools K n R l P k J g t b)
    {p : Skin.Return K n R l} (hp : O.wCut p) :
    Maps (Split.openStage T p) O.wRound O.wNew := by
  intro x hx v
  unfold Split.openStage Split.runCut Split.prep at v ⊢
  erw [carry,link,post,carry,input,post,carry]
  let u := out T.initial x v.1
  exact ⟨hx,hp (Split.ask u.1 x.1 u.2).2.2 hx v.2⟩

theorem wFinish (T : Split.Tools K n R l P k J g t b) (p : Skin.Call K n R l)
    {q : Skin.Return K n R l} (hq : O.wCut q) :
    Maps (Split.finish T p q) O.wPending (Next O.wRound O.wFrames) := by
  apply Maps.branch
  · intro x _ v
    rw [post]
    trivial
  · intro x hx v
    have hy := hq _ (O.wOffered hx) v
    erw [post,carry,input]
    exact ⟨⟨hx.1.1,hy⟩,⟨hx.1.1,hx.2⟩,hx.1.1,hy⟩

theorem wStage {T : Split.Tools K n R l P k J g t b} (ht : O.wPlot T)
    {p : Skin.Return K n R l} (hp : O.wCut p) (z : Skin.Call K n R l)
    {q : Skin.Return K n R l} (hq : O.wCut q) :
    Maps ((Split.openStage T p).link (T.plot.link (Split.finish T z q)))
      O.wRound (Next O.wRound O.wFrames) :=
  (O.wOpen T hp).link (Maps.link ht (O.wFinish T z hq))

variable {o : Twin.World} (A : Origin o.El l R)

theorem dBase (F : ∀ o : Twin.World, Fitter o.El n 0 J) (eF : coherent% F) :
    A.dOpen ((Flag.base_opening (l:=l) (P:=P) F eF).program o) := by
  intro x hx v
  change A.dNew (out (Jet.plain ((pair (atom .copy) (toFit (F o))).seq bypassCode)).carry x v)
  erw [carry,plain]
  exact ⟨hx,hx.2⟩

theorem dOpening (F : ∀ o : Twin.World, Fitter o.El n k J) (eF : coherent% F)
    (h : Flag.CutBound n l P none (min n (k*Ball.quota J)) t b c)
    (hp : A.dCut (h.program o)) :
    A.dOpen ((Flag.opening_ok F eF h).program o) := by
  intro x hx v
  change A.dNew (out (((((h.program o).input ((atom .snd).proj₂
    (X:=Flag.Prepared o.El n l))).carry.applyB Flag.afterCode).input (Flag.prepCode (F o))).carry) x v)
  erw [carry,input,post,carry,input]
  exact ⟨hx,hp (Flag.ask x.2 x.1 ((F o).fit x.2 x.1.2.2.1)).2.2 hx v⟩

variable {v r d : ℕ}
theorem dClosing (T : ∀ o : Twin.World, Glass o.El n t) (eT : coherent% T)
    (F : ∀ o : Twin.World, Families o.El n J) (eF : coherent% F)
    (hg : sizeOK P n J D g) (p : Flag.CallBound n l P (some g) a b c)
    (q : Flag.Adaptive n l P g u r v d) (k : ℕ) (hq : A.dCut (q.program o)) :
    A.dClose ((Flag.closing_ok T eT F eF hg p q k).program o) := by
  intro x hx w
  change Next A.dRound A.dFrames (out
    ((Flag.finish (T o) P (p.program o) (q.program o)).input (Flag.planInput (F o) D k)) x w)
  erw [input]
  exact A.dFinish (T o) P (p.program o) hq _ hx w

variable {U W B C z e f h : ℕ}

theorem dCombine (T : ∀ o : Twin.World, Glass o.El n t) (eT : coherent% T)
    (hj : n+n ≤ 2^J) (p : Flag.Opening n l P k a b c)
    (q : Flag.Closing n l P k J U u v r B C)
    (hp : A.dOpen (p.program o)) (hq : A.dClose (q.program o))
    (x : Flag.Message o.El n l) (hx : A.dIn x)
    (w : ((Flag.combine T eT hj p q).program o).Space) :
    let step := (p.program o).carry.link (q.program o)
    let y := (x,(0 : Price n))
    Many A.dRound A.dFrames step (Flag.undoCode (T o)) Flag.backupD
      (rounds n J k) y w ∧
    out ((Flag.combine T eT hj p q).program o) x w =
      out (Jet.many step (Flag.undoCode (T o)) Flag.backupD (rounds n J k)) y w := by
  let step := (p.program o).carry.link (q.program o)
  let loop := Jet.many step (Flag.undoCode (T o)) Flag.backupD (rounds n J k)
  exact ⟨many _ _ step (Flag.undoCode (T o)) Flag.backupD (Maps.link hp hq) (rounds n J k) (x,0) hx w,input Flag.fromZero loop x w⟩

theorem wCombine (T : ∀ o : Twin.World, Split.Tools o.El n R l P k J g t b)
    (eT : coherent% T) (hj : n+n ≤ 2^J)
    (p : Split.CutBound n R l P none (min n (k*Ball.quota J)) U d c)
    (z₀ : Split.CallBound n R l P (some g) a z e)
    (q : Split.Adaptive n R l P g u W v f)
    (ht : A.wPlot (T o)) (hp : A.wCut (p.program o)) (hq : A.wCut (q.program o))
    (x : Skin.Message o.El n R l) (hx : A.wIn x)
    (w : ((Split.combine T eT hj p z₀ q).program o).Space) :
    let step := (Split.openStage (T o) (p.program o)).link
      ((T o).plot.link (Split.finish (T o) (z₀.program o) (q.program o)))
    let y := (x,(0 : Price n))
    Nest A.wRound A.wFrames step Split.backupD (Split.restore (T o))
      (rounds n J k) y w ∧
    out ((Split.combine T eT hj p z₀ q).program o) x w =
      out (Jet.nest step (Split.restore (T o)) Split.backupD (rounds n J k)) y w := by
  let step := (Split.openStage (T o) (p.program o)).link
    ((T o).plot.link (Split.finish (T o) (z₀.program o) (q.program o)))
  let loop := Jet.nest step (Split.restore (T o)) Split.backupD (rounds n J k)
  exact ⟨nest _ _ step Split.backupD (Split.restore (T o)) (A.wStage ht hp (z₀.program o) hq) (rounds n J k) (x,0) hx w,input Split.fromZero loop x w⟩

/-- The top-level paired solver is called twice on the same initial
factors. Only the second hint depends on the first result. -/
theorem submitted (T : Kit K O.N O.r a) (hr : O.r ≤ R)
    (p : Skin.Call K O.N R l) (hp : Split.Computes p P none t b) (hc : p.cost ≤ t)
    (w : Wt O.N) (v : (Skin.Final.submitOne T hr p hp hc).jet.Space) :
    let x := (O.s,O.U,O.V,w)
    let init := out (randomize (Skin.Final.startCode T R)) x v.1
    let y := Split.beginMsg init
    let z := Split.againMsg (y,out p y v.2.1)
    O.wIn y ∧ O.wIn z ∧
      out (Skin.Final.submitOne T hr p hp hc).jet x v =
        Split.save (z,out p z v.2.2) := by
  have hi := O.start T hr w v.1
  refine ⟨hi,hi,?_⟩
  change out ((randomize (Skin.Final.startCode T R)).link (Split.twice p))
    (O.s,O.U,O.V,w) v = _
  unfold Split.twice
  erw [link,input,link,input,post,carry,carry]
  rfl

end WLMI.Height.Origin
end
