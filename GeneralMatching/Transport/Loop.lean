import GeneralMatching.Transport.Advance
import Near.Account

/-! 供給列付きの絞り込みプログラム。停止時の生存辺と同じ実行の費用。 -/
namespace GM.Trans
open WM WM.Root WM.Engine WM.Machine WM.Machine.Code
open Flow (Changes)
open Stage (Impl Fees)
noncomputable section

variable {A σ : Type} {h : ℕ}

def loopRun (h : ℕ) (p : Impl A σ) (i : Args A) :=
  iterate (Engine.step p i.1 i.2.2.2) (Engine.fuel i.1) (Trans.boot h p i)

def filterRun (h : ℕ) (p : Impl A σ) (i : Args A) :=
  (loopRun h p i).elim (fun _ => i.2.2.2) id

namespace P

def body (h : ℕ) (p : Impl A σ) : Code ℝ (fun u : Args A × Memory σ h =>
    Engine.step p u.1.1 u.1.2.2.2 u.2) :=
  ((arg.fst.fst.pair arg.fst.snd.snd.snd).pair arg.snd).seq (Engine.P.step h p)
def loopRun (h : ℕ) (p : Impl A σ) : Code ℝ (Trans.loopRun h p) :=
  loop (arg.fst.seq Engine.P.fuel) (Trans.P.boot h p) (body h p)
def filterRun (h : ℕ) (p : Impl A σ) : Code ℝ (Trans.filterRun h p) :=
  caseSum (loopRun h p) arg.fst.snd.snd.snd arg.snd

theorem body_time (p : Impl A σ) (i : Args A) (x : Memory σ h) :
    ((body h p).run (i,x)).time + 6 ≤ (Engine.P.step h p).time ((i.1,i.2.2.2),x)+40 := by
  change (body h p).time (i,x)+6 ≤ _
  unfold body
  scalar_time
  omega

theorem filter_time (p : Impl A σ) (i : Args A) (h : ℕ) :
    (filterRun h p).time i ≤ (Trans.P.boot h p).time i +
      (runLoop (fun x => (body h p).run (i,x)) (Engine.fuel i.1) (Trans.boot h p i)).time+215 := by
  have hf := Engine.P.fuel_time i.1
  have ht : (filterRun h p).time i ≤ (loopRun h p).time i+15 := by
    unfold filterRun
    scalar_time
    cases Trans.loopRun h p i <;> simp only [Sum.elim] <;> omega
  apply ht.trans
  unfold loopRun
  simp only [time,Code.run,Code.value,Op.eval_eq,Op.steps]
  unfold time at hf
  omega

end P

variable {D : Size} {G : Net} {d : Changes} {f : Fees} {p : Impl A σ} {a : A}
  {R : Stage.Inv σ} {j r v : ℕ} {x : Memory σ D.h} {X : Scale.Vec Item} {opt : Scale.Biprice}

theorem sweep (e : Ready D G f p a R) (c : Fractional.Certificate (sys G d) D.M X opt)
    (live : Running D G d R j r x v) (k : ℕ) (hk : j+k = D.budget) :
    let i := (D.cfg G.r,a,d,G.edges)
    ∃ l, iterate (Engine.step p (D.cfg G.r) G.edges) k x=.inr l ∧ Retained G d X l ∧
      (runLoop (fun z => (P.body D.h p).run (i,z)) k x).time + D.price f*r ≤
        D.credit v + (D.query f+40)*k + D.finish + D.price f*(D.F.card*D.budget) := by
  induction k generalizing j r v x with
  | zero =>
    have small := (order e c live).1
    omega
  | succ k ih =>
    have step := P.body_time p (D.cfg G.r,a,d,G.edges) x
    dsimp only at step ⊢
    rcases one e c live with ⟨l,stop,sol,cost⟩ | ⟨y,d',u,go,next,cost⟩
    · obtain ⟨hj,hr⟩ := order e c live
      have saved := Nat.mul_le_mul_left (D.price f) (hr.trans (Nat.mul_le_mul_left _ hj.le))
      refine ⟨l,by rw [iterate,stop],sol,?_⟩
      simp only [runLoop,Code.value,stop,Nat.mul_succ]
      omega
    · obtain ⟨l,finish,sol,paid⟩ := ih next (by omega)
      refine ⟨l,by rw [iterate,go]; exact finish,sol,?_⟩
      simp only [runLoop,Code.value,go,Nat.mul_succ]
      rw [Nat.mul_add] at paid
      omega

theorem filter_spec (e : Ready D G f p a R) (c : Fractional.Certificate (sys G d) D.M X opt)
    (leg : Flow.legal D.n d) (len : d.length ≤ D.M) :
    let i := (D.cfg G.r,a,d,G.edges)
    Retained G d X (filterRun D.h p i) ∧ (P.filterRun D.h p).time i ≤ D.total f := by
  let i := (D.cfg G.r,a,d,G.edges)
  obtain ⟨v,hx,hb⟩ := init e leg len
  obtain ⟨l,stop,sol,paid⟩ := sweep e c hx D.budget (Nat.zero_add _)
  have eq : loopRun D.h p i = .inr l := stop
  refine ⟨by change Retained G d X (filterRun D.h p i); rw [filterRun,eq]; exact sol,?_⟩
  have sum := P.filter_time p i D.h
  rw [show Engine.fuel i.1 = D.budget from rfl] at sum
  unfold Size.total
  dsimp only [i] at sum ⊢
  omega

abbrev Task := ℕ × ℕ × Changes × ListE

def reduce (t : Near.Plan) (i : Task) :=
  filterRun t.H (Near.system t) (Near.cfg t i.1 i.2.1,Near.data t i.1,i.2.2)

def P.reduce (t : Near.Plan) : Code ℝ (Trans.reduce t) :=
  (((arg.fst.pair arg.snd.fst).seq (Near.P.cfg t)).pair
    ((arg.fst.seq (Near.P.data t)).pair arg.snd.snd)).seq (P.filterRun t.H (Near.system t))

theorem reduce_spec {t : Near.Plan} {L : ℕ} (large : Near.Good t L)
    (small : G.m+G.n ≤ 2^L) (simple : Simple G)
    (c : Fractional.Certificate (sys G d) ((2^L : ℕ) : ℝ) X opt)
    (leg : Flow.legal (Chain.n L) d) (len : d.length ≤ 2^L) :
    Retained G d X (reduce t (L,G.r,d,G.edges)) ∧
      (P.reduce t).time (L,G.r,d,G.edges) ≤ Near.cost t L + Near.setupFee t L := by
  obtain ⟨kept,cost⟩ := filter_spec (Near.ready large small simple) c leg len
  refine ⟨kept,?_⟩
  have hd := Near.P.data_time t L
  have hc := Near.P.cfg_time t L G.r
  change (P.filterRun t.H (Near.system t)).time (Near.cfg t L G.r,Near.data t L,d,G.edges) ≤
    Near.cost t L at cost
  unfold P.reduce Near.setupFee
  scalar_time
  generalize (2:ℕ)^L = M at *
  omega

end
end GM.Trans
