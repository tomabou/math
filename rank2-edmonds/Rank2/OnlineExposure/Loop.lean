import Rank2.OnlineExposure.Numeric
import Rank2.OnlineExposure.Certificate
import Rank2.Online.Descend

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Rank2.OnlineExposure
open Online Internal Internal.Cut Expose Expose.Play Expose.Device OnlineInner
variable {m d k L c a b : ℕ} {A B : Wire}
variable {K I J : Type} {N n l i w j u : ℕ} {D : Wire}
variable {f : Gear d m k} {G : Roads m} {P Q : Claim m} {J R : Request m}

namespace Program

def ask (d k : ℕ) (p : Tag m) (go : Bool → Script d m k) : Script d m k :=
  Cmd.branch (queryEC d k p) (fun _ => go true) (fun _ => go false)

def check (k : ℕ) (σ : Fin 6 → Fin m) (hd : 6 ≤ d) (go : Unit → Script d m k) :
    Script d m k :=
  Cmd.branch (alarmEC k σ hd) (fun _ => Cmd.attach (leaveEC k σ hd)) go

variable {hd : 6 ≤ d} {go : Unit → Script d m k}

theorem Cert.ask {p : Tag m} {q : Bool → Script d m k}
    (hk : ∀ v, Cert f i w (withClaim J (Play.flag p v)) (q v)) :
    Cert f i (askFee k+w) J (Program.ask d k p q) := by
  constructor
  intro K _ _ g h j z a C b u D e hh
  rw [Program.ask,Cmd.code_branch]
  refine (Yields.cond (query_ok e.data p)
    (fun h => (hk true).run e ⟨hh,iff_of_true rfl h⟩)
    (fun h => (hk false).run e ⟨hh,iff_of_false Bool.false_ne_true h⟩)).weaken ?_ ?_
  · unfold askFee; omega
  unfold capH; dsimp only; omega

theorem Cert.check {σ : Fin 6 → Fin m}
    (hk : Cert f i w (withWindow J σ) (go ())) :
    Cert f i (testFee k+w) J (Program.check k σ hd go) := by
  constructor
  intro K _ _ g h j z a C b u D e hh
  rw [Program.check,Cmd.code_branch,Cmd.code_attach]
  refine (Yields.cond (alarm_ok e.data σ hd)
    (fun h₀ => (leave_ok e.data e.current h₀ hd).weaken
      (show exitW m k ≤ w+Device.reserve m k by unfold Device.reserve; omega)
      (show exitH k (Book.factorH j) ≤ capH f j by unfold capH; dsimp only; omega))
    (fun h₀ => hk.run e ⟨hh,not_not.mp h₀⟩)).weaken ?_ ?_
  · unfold testFee; omega
  unfold capH; dsimp only; omega

def series (k : ℕ) (σ : Fin n → Fin 6 → Fin m) (hd : 6 ≤ d)
    (go : Unit → Script d m k) (j : ℕ) (hj : j ≤ n) : Script d m k :=
  descend (P:=fun i => i ≤ n → Script d m k)
    (fun _ _ => go ())
    (fun i rest hi => check k (σ ⟨i,hi⟩) hd (fun _ => rest () (Nat.le_of_succ_le hi))) j hj

theorem Cert.series {σ : Fin n → Fin 6 → Fin m} {hj : j ≤ n}
    (hq : Cert f i w R (go ()))
    (hyp : ∀ {K : Type} [Field K] {M : Surface m K}, J K M →
      (∀ t : Fin n, t.val < j → Tiny (window M (σ t))) → R K M) :
    Cert f i (j*testFee k+w) J (Program.series k σ hd go j hj) := by
  induction j generalizing J with
  | zero =>
    rw [zero_mul,zero_add]
    exact hq.infer (fun e => hyp e (fun _ h => (Nat.not_lt_zero _ h).elim))
  | succ j ih =>
    rw [Nat.succ_mul,add_comm _ (testFee k),add_assoc]
    refine Cert.check (σ := σ ⟨j,hj⟩) (hd:=hd)
      (go:=fun _ => Program.series k σ hd go j (Nat.le_of_succ_le hj)) ?_
    apply ih
    intro K _ M e h
    apply hyp e.1
    intro t ht
    by_cases he : t.val = j
    · rw [show t = ⟨j,hj⟩ from Fin.ext he]; exact e.2
    exact h t (by omega)

def dense (k : ℕ) (hd : 6 ≤ d) (go : Unit → Script d m k) : Script d m k :=
  series k (n:=m*m) (fun t => pairWindow (finProdFinEquiv.symm t)) hd go _ le_rfl

theorem Cert.dense (hk : Cert f i w (withLocal J) (go ())) :
    Cert f i (m*m*testFee k+w) J (Program.dense k hd go) := by
  apply Cert.series hk
  intro K _ M e h
  refine ⟨e,getLocal fun t => ?_⟩
  simpa using h (finProdFinEquiv t) (Fin.isLt _)

theorem Wins.ask {p : Tag m} {q : Bool → Script d m k}
    (hk : ∀ v, Wins f G i n (add P (Play.flag p v)) (q v)) :
    Wins f G i (1+n) P (Program.ask d k p q) := by
  refine Cert.pay (Cert.ask (w := bill f i n) ?_) ?_
  · exact fun v => Cert.infer (hk v) (fun e => ⟨e.1.1,e.1.2,e.2⟩)
  rw [bill_add,one_mul]
  exact Nat.add_le_add_right (ask_le k) _

theorem Wins.check {σ : Fin 6 → Fin m}
    (hk : Wins f G i n (add P (site σ)) (go ())) :
    Wins f G i (1+n) P (Program.check k σ hd go) := by
  refine Cert.pay (Cert.check (w := bill f i n) ?_) ?_
  · exact Cert.infer hk (good_window G σ P)
  rw [bill_add,one_mul]
  exact Nat.add_le_add_right (test_le k) _

theorem Wins.dense (hk : Wins f G i n (add P (Play.dense m)) (go ())) :
    Wins f G i (m*m+n) P (Program.dense k hd go) := by
  refine Cert.pay (Cert.dense (w := bill f i n) ?_) ?_
  · exact Cert.infer hk (fun e => ⟨e.1.1,e.1.2,Shield.dense e.1.1 e.2⟩)
  rw [bill_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (test_le k)) _

def finish (k : ℕ) (hd : 6 ≤ d) (x y r : Fin m) : Script d m k :=
  dense k hd (fun _ => Cmd.attach (replyEC d k x y r))

theorem Wins.finish {x y r : Fin m}
    (he : ∀ {K : Type} [Field K] {W : Cells m K}, P K W →
      (∃ k, Whole W k) ∨ Roots W x y r) :
    Wins f G i n P (Program.finish k hd x y r) := by
  refine Cert.pay (w := m*m*testFee k + 0) (Cert.dense ?_) (by unfold Device.bill; omega)
  constructor
  intro K _ _ g h j z a C b u D e hh
  rw [Cmd.code_attach]
  exact (final_ok e.data e.current hh.1.1 hh.2 (x := x) (y := y) (r := r) (he hh.1.2)).weaken
    (by unfold Device.reserve; omega) (by unfold capH; dsimp only; omega)


end Program

end Rank2.OnlineExposure
