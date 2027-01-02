import NR15.Descent.First
import NR15.Ice.Base
import NR15.Shoal.Cabinet
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Veil

open NR53 NR53.Front NR53.Phys NR53.Phys.Uncut NR53.Repair NR53.Repair.Actual.Middle
open NR15.Run NR15.Slope
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {U : I → ℝ}
  {v w : Pencil F} {x y : Slope.Panel F} {z z' : Cabinet F} {n k m : ℕ} {u : ℝ}

def piles (z : Pencil F) : Pencil F :=
  ((z.1.1,fun i => thinPile (z.stack i)),z.2)
def panel (x : Slope.Panel F) : Slope.Panel F := (piles x.1,x.2)

theorem pop (z : Pencil F) (b : Bool) :
    tab (blankPile F) z.dims.1 ((piles z).newPile b) =
      fun i => thinPile (tab (blankPile F) z.dims.1 (z.newPile b) i) := by
  funext i
  have h : (piles z).flag b i = z.flag b i := rfl
  simp only [tab,Pencil.newPile,h]
  split
  · split <;> rfl
  rfl

theorem take (z : Pencil F) (b : Bool) (R : ℕ) :
    (piles z).take b R = piles (z.take b R) := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    exact pop z b
  rfl

theorem page (z : Pencil F) (i : ℕ) :
    Slope.page (piles z) i = Slope.page z i := rfl

theorem lists (z : Pencil F) (i : ℕ) : Slope.names (piles z) i = Slope.names z i := by
  unfold Slope.names
  rw [page]
  rfl

theorem stamped (z : Pencil F) (i h R : ℕ) (A : Grid F) :
    records (piles z) A i R h = records z A i R h := by
  have g : entry (piles z) A i R = entry z A i R := rfl
  simp only [records,lists,sectionAt,g]

theorem step (x : Slope.Panel F) (i h : ℕ) :
    Slope.stage (panel x) i h = panel (Slope.stage x i h) :=
  Prod.ext (take (fund x.1 i) (side x.1 i) 0) (Prod.ext rfl (stamped x.1 i h _ _))

theorem conjugate {X : Type} {p : Row X X} {test : X → Bool} (g : X → X)
    (act : ∀ a b t, p a b t → p (g a) (g b) t) (eq : ∀ a, test (g a) = test a)
    {a b : X} (h : Stopped p test (a,k) b u) :
    Stopped p test (g a,k) (g b) u := by
  obtain ⟨l,t,v,w,s,j⟩ := h
  refine ⟨l,t,?_,w,(eq _).trans s,j⟩
  change Walk p a b t l at v
  change Walk p (g a) (g b) t l
  clear w s j
  induction v with
  | nil => exact .nil _
  | cons f _ ih => exact .cons (act _ _ _ f) ih

theorem seek_eq {X : Type} {f : X × ℕ → Bool} {x y : X} (h : ∀ i, f (x,i) = f (y,i)) (n : ℕ) :
    seek f x n = seek f y n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seek,seek,h,ih]

theorem locate (a : Scan F) :
    Slope.locate (a.1,a.2.1,piles a.2.2) = Slope.locate a :=
  seek_eq (f:=Slope.test) (x:=((a.1,a.2.1,piles a.2.2),tally a)) (y:=(a,tally a))
    (fun _ => rfl) _

open NR15.Pursuit
def job (a : Pursuit.Job F) : Pursuit.Job F := (a.1,panel a.2.1,a.2.2)

theorem series_map {a b : Pursuit.Job F} (h : series a b u) : series (job a) (job b) u := by
  refine conjugate (p:=Pursuit.action) (test:=Pursuit.more) job ?_ (fun _ => rfl) h
  rintro q _ t ⟨s,rfl,r⟩
  refine ⟨s,?_,?_⟩
  · have v : Slope.go (Pursuit.data (job q)) = panel (Slope.go (Pursuit.data q)) := step .. 
    have e (a : Slope.Panel F) : Pursuit.search q.1.1 (panel a) = Pursuit.search q.1.1 a :=
      locate (q.1.1.1,q.1.1.2,a.1)
    change job (Pursuit.advance q) = _
    unfold Pursuit.advance
    rw [v]
    exact Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (e _).symm))
  have eq : Slope.arm (Pursuit.data (job q)) = Slope.arm (Pursuit.data q) := lists .. 
  rw [Slope.cost,eq]
  exact r

open NR15.Descent

def ask (w : Ask F) : Ask F := (w.1,panel w.2)
def call (w : Call F) : Call F := (ask w.1,w.2)
def loc (w : Loc F) : Loc F := (call w.1,w.2)
def receipt (r : Descent.Receipt F) : Descent.Receipt F := (panel r.1,r.2)

theorem dispatch (w : Ask F) (d : ℕ) (A : Mem Chain.Strip) :
    loc (Descent.dispatch w d A) = Descent.dispatch (ask w) d A :=
  Prod.ext (Prod.ext rfl (locate (scanAt w)).symm) rfl

theorem action (q u : Loc F) (b : ℝ) (a : Descent.action q u b) :
    Descent.action (loc q) (loc u) b := by
  obtain ⟨e,r,⟨h,v,g,rfl⟩,w,rfl⟩ := a
  exact ⟨e,receipt (Descent.take q.1 v),⟨h,job v,series_map g,rfl⟩,w,dispatch ..⟩

theorem runs {q : Ask F} {r : Descent.Record F} (a : Descent.runs q r u) :
    Descent.runs (ask q) (panel r.1,r.2) u := by
  obtain ⟨e,s,⟨h,b,w⟩,rfl⟩ := a
  refine ⟨e,loc s,⟨h,b,?_⟩,rfl⟩
  have f := conjugate (p:=Descent.action) (test:=Descent.again) loc action (fun _ => rfl) w
  rw [dispatch] at f
  exact f

theorem run {v : Descent.SetUp} {r : Descent.Record F}
    (a : openRun (v,z) r u) :
    openRun (v,Uncut.thin z) (panel r.1,r.2) u := by
  have b : ask (v,beginAt z) = (v,beginAt (Uncut.thin z)) := rfl
  have t := runs (q:=(v,beginAt z)) (r:=r) a
  rw [b] at t
  exact t

theorem match_floor (x : Slope.Panel F) (d : ℕ) :
    Ice.Match (Shoal.floor d x) (Shoal.floor d (panel x)) :=
  ⟨rfl,rfl,rfl,fun _ => ⟨rfl,fun _ h k => (not_lt_of_ge h k).elim⟩⟩

end NR15.Veil
