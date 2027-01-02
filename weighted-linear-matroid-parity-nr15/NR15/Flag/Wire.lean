import NR15.Flag.ConsentProfile
import NR15.Flag.Arrival

/-! The physical entry reads the marked costs, live masks and numerical
tree from the same digit record. In particular the probes need neither
the logical index nor a stored copy of the shifted charges. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Flag.Consent
open NR53 NR53.Branched NR53.Phys NR53.Phys.Uncut
variable {I : Type*} {F : Type} [Field F] [DecidableEq F] {t : Digit.Stage F}
  {s : Digit.Frame F} {v : RankedGrid F} {b M : ℕ} {δ : ℝ}

def cost (t : Digit.Stage F) (s : Digit.Frame F) := work (job t s)
def source (t : Digit.Stage F) (s : Digit.Frame F) (v : RankedGrid F) :=
  (t.record s,v)
def input (t : Digit.Stage F) (s : Digit.Frame F) (b M : ℕ) (v : RankedGrid F) :=
  (source t s v,b,M)

section
variable (T : I → Digit.Stage F) (X : I → Digit.Frame F)

theorem paid_job :
    Paid F (fun i => (T i).record (X i)) (fun i => Decision.parts (job (T i) (X i)))
      (fun i => cost (T i) (X i)) := by
  let a := fun i => (T i).record (X i)
  let d := fun i => cost (T i) (X i)
  have h : Budget d := (readyWork (fun i => job (T i) (X i))).budget
  have e i : ((T i).pairs:ℝ) ≤ d i := (Forest.box (plain (job (T i) (X i)))).2.1
  have c := Paid.input (F:=F) (a:=a) (T:=d)
  let Row := (Input F × Phase.TreeData) × Digit.Bare F
  have w := Fixed.var (F:=F) (X:=Row)
  have x := Fixed.var (F:=F) (X:=Row × ℕ)
  have y := x.fst.fst.fst.snd.snd.get x.snd
  have k := (x.fst.snd.snd.fst.get x.snd).branch (.int 4) (.int 0)
  have l := w.fst.fst.fst.snd.payTab (.int 0) (y.minus k) a h e
  have r := c.fst.snd.fst.pair c.snd.fst.snd.fst
  have z := c.fst.fst.fst.pair (l.pair (r.pair c.snd.fst.fst.snd))
  exact z.pair c.snd.fst.snd.snd.fst

theorem paid_scarce :
    Paid F (fun i => (T i).record (X i)) (fun i => scarce (T i) (X i))
      (fun i => cost (T i) (X i)) := by
  have q := (readyWork (fun i => job (T i) (X i))).budget
  have z := paid_job T X
  have y := z.pair ((Fixed.num 0).paid _ q)
  exact (y.seq (paid_capPlan (fun i => Decision.parts (job (T i) (X i))) (fun _ => 0))).fst.snd

theorem paid_limit :
    Paid F (fun i => (T i).record (X i))
      (fun i => Events.horizon (job (T i) (X i))) (fun i => cost (T i) (X i)) :=
  (paid_job T X).seq (Events.paid_horizon (fun i => Decision.parts (job (T i) (X i))))

end

theorem Active.valid (a : Active t s) : Window.Valid (job t s) := by
  obtain ⟨_,_,w⟩ := a.sites
  exact ⟨t.pairs,t.a.2.2.2.1,t.array.matrix,rates t s ∘ Fin.val,(t.read s).chosen,
    (t.read s).live,(t.read s).dual,w.depot,masks⟩


theorem preferred_shorten {z : Depot F} {a : Mem ℕ} {j k : ℕ}
    (p : Window.Preferred z a k) (l : j ≤ k) : Window.Preferred z a j := by
  induction k, l using Nat.le_induction with
  | base => exact p
  | succ k _ ih => exact ih ⟨p.1,fun b i => (p.2 b i).reduce⟩

structure Board (t : Digit.Stage F) (s : Digit.Frame F) (b M : ℕ) (v : RankedGrid F)
    : Prop extends Active t s where
  slot : 0 < b
  time : 0 < M
  grid : Window.Stored s.1.2.2.1.1 v.1
  order : Window.Preferred s.1.2.2.1.1 v.2 (4*M+2)

local notation "x" => job t s
local notation "y" => plan t s M
theorem Board.setup (a : Board t s b M v) :
    Window.Setup x v (Window.height x b) (Window.columns x b) b :=
  Window.setup a.valid a.grid a.slot

theorem Board.launch (a : Board t s b M v) :
    Motion.Launch y b v := by
  obtain ⟨_,_,u⟩ := a.toActive.sites
  refine ⟨⟨_,_,_,_,_,u.fit⟩,a.sums,a.slot,u.positive a.time,a.grid,preferred_shorten a.order ?_⟩
  have : Motion.horizon y ≤ M := min_le_left .. 
  omega

theorem Board.exact (a : Board t s b M v) : Decision.Exact x M := by
  obtain ⟨_,_,u⟩ := a.toActive.sites
  exact u.capped

end NR15.Flag.Consent
