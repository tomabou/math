import GMP.Strict.Solver
import GMP.Ownership.Live

/-!
# Counting owners in the guarded execution

An array name can be issued only by a fresh dense array or by a sparse
reservation when the procedure contains no fills. Each action contributes
at least one assignment to the checked log. The name annotation follows
the returned values even when an out-of-range sparse read becomes shorter.
-/

namespace GMP.Execution.Ownership.SafeNames

variable {F X Y : Type} [Field F] [DecidableEq F]

private theorem observed {t : ScalarTerm F X Y} {x : X} {z : Log Y} (h : t.Safe x z) :
    (t.eval x).1 = z.1 :=
  (Code.safe_result (p := .observe t) (x := x) (z := z) h).1.symm

private theorem output {p : Code F X Y} {x : X} {z : Log Y} (h : p.Safe x z) (s : Bank) :
    (run p x s).result.1 = z.1 :=
  (congrArg Prod.fst (run_good p x s).same).trans (Code.safe_result h).1.symm

private def Paid (p : Code F X Y) : Prop :=
  ∀ (x : X) (z : Log Y) (s : Bank), p.Safe x z →
    (run p x s).bank.next ≤ s.next + z.2.count .assign

private theorem rounds_paid {p : Code F (ℕ × X) X} (hp : Paid p)
    (n i : ℕ) (x : X) (z : Log X) (s : Bank) (h : Physical.repeatFrom p.Safe n i x z) :
    (rounds (run p) n i x s).bank.next ≤ s.next + z.2.count .assign := by
  induction n generalizing i x z s with
  | zero => exact Nat.le_add_right _ _
  | succ n ih =>
    rw [Physical.repeatFrom] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    let y := run p (i,x) (s.pair .empty)
    have u : y.bank.next ≤ s.next + a.2.count .assign := hp _ _ _ ha
    have v := ih (i+1) a.1 b y.bank hb
    rw [rounds]
    simp only [output ha,List.count_cons,List.count_append]
    unfold y at *
    omega

private theorem early_paid {p : Code F (ℕ × X) (X × Bool)} (hp : Paid p)
    (n i : ℕ) (x : X) (z : Log X) (s : Bank) (h : Physical.stopFrom p.Safe n i x z) :
    (early (run p) n i x s).bank.next ≤ s.next + z.2.count .assign := by
  induction n generalizing i x z s with
  | zero => exact Nat.le_add_right _ _
  | succ n ih =>
    rw [Physical.stopFrom] at h
    obtain ⟨a,ha,k⟩ := h
    let y := run p (i,x) (s.pair .empty)
    have u : y.bank.left.next ≤ s.next + a.2.count .assign := hp _ _ _ ha
    rw [early]
    simp only [output ha]
    split at k
    · rename_i flag
      subst z
      rw [ite_eq_left flag]
      simp only [List.count_cons,List.count_append]
      unfold y at *
      omega
    · rename_i flag
      obtain ⟨b,hb,rfl⟩ := k
      have v := ih (i+1) a.1.1 b y.bank.left hb
      rw [ite_eq_right flag]
      simp only [List.count_cons,List.count_append]
      unfold y at *
      omega

private theorem paid (p : Code F X Y) (clean : p.noFill = true) : Paid p := by
  induction p with
  | value | observe | update | store | sparseWrite | append | exchange =>
    intro x z s h
    exact Nat.le_add_right _ _
  | alloc | extend =>
    intro x z s h
    contradiction
  | fresh =>
    intro x z s h
    change Execution.fresh x = z at h
    subst z
    exact Nat.le_refl _
  | reserve =>
    intro x z s h
    rw [Code.Safe,Bounded.reserve_only,Physical.only] at h
    subst z
    exact Nat.add_le_add_left (show 1 ≤ Bounded.headerEvents.count .assign by decide) _
  | input v q ih =>
    intro x z s h
    exact ih clean (v.run x) z (s.as (route v s.owners)) h
  | output p v ih =>
    intro x z s h
    rw [Code.Safe,Physical.post] at h
    obtain ⟨a,ha,rfl⟩ := h
    exact ih clean x a s ha
  | frame p ih =>
    intro x z s h
    rw [Code.Safe,Physical.carry] at h
    obtain ⟨a,ha,rfl⟩ := h
    exact ih clean x.2 a s.right ha
  | branch t p q yes no =>
    intro x z s h
    rw [Code.Safe,Physical.choose] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨cp,cq⟩ := Bool.and_eq_true_iff.mp clean
    simp only [run,decideBranch,observed ha,List.count_cons,List.count_append]
    split at hb
    · rename_i test
      rw [ite_eq_left test]
      have := yes cp x b s hb
      omega
    · rename_i test
      rw [ite_eq_right test]
      have := no cq x b s hb
      omega
  | bind t q ih =>
    intro x z s h
    rw [Code.Safe,Physical.join] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    let s' := (s.as (clear (resultFormat t))).pair s.owners
    have hq : (run q (x,a.1) s').bank.next ≤ s.next + b.2.count .assign :=
      ih clean (x,a.1) b s' hb
    simp only [run,beside,follow,post,observed ha,List.count_cons,List.count_append]
    unfold s' at *
    omega
  | pipe p q first next =>
    intro x z s h
    rw [Code.Safe,Physical.join] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨cp,cq⟩ := Bool.and_eq_true_iff.mp clean
    have hp := first cp x a s ha
    have hq := next cq a.1 b (run p x s).bank hb
    simp only [run,follow,output ha,List.count_cons,List.count_append]
    omega
  | invoke d v p q first next =>
    intro x z s h
    rw [Code.Safe,Physical.join] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨cp,cq⟩ := Bool.and_eq_true_iff.mp clean
    let y := run p (v.run x) (s.as (clear d))
    have hp : y.bank.next ≤ s.next + a.2.count .assign :=
      first cp (v.run x) a (s.as (clear d)) ha
    have hq : (run q (x,a.1) (y.bank.pair s.owners)).bank.next ≤
        y.bank.next + b.2.count .assign :=
      next cq (x,a.1) b (y.bank.pair s.owners) hb
    simp only [run,beside,follow,post,output ha,List.count_cons,List.count_append]
    unfold y at *
    omega
  | loop n p ih =>
    intro x z s h
    exact rounds_paid (ih clean) (n.run x) 0 x z s h
  | untilFlag n p ih =>
    intro x z s h
    exact early_paid (ih clean) (n.run x) 0 x z s h

/-- The balance inequality uses assignments in the very same guarded run. -/
theorem balance {p : Code F X Y} {x : X} {z : Log Y}
    (clean : p.noFill = true) (h : p.Safe x z) (s : Bank) :
    (run p x s).result.1 = z.1 ∧ Balance s (run p x s).bank (z.2.count .assign) := by
  have old := (run_good p x s).balance
  exact ⟨output h s,old.monotone,paid p clean x z s h,old.total⟩

/-- A syntactic layout derivation gives the correspondence between the
guarded value and the tree of live names, with the same charge. -/
theorem checked_layout {p : Code F X Y} {x : X} {z : Log Y} {s : Bank}
    {a : Layout F X} {b : Layout F Y} (t : Typed p a b) (fit : a.Fits x s.owners)
    (single : s.Unique) (clean : p.noFill = true) (h : p.Safe x z) :
    let r := run p x s
    b.Fits z.1 r.bank.owners ∧ r.bank.Unique ∧
      s.next ≤ r.bank.next ∧ r.bank.next ≤ s.next + z.2.count .assign := by
  obtain ⟨eq,bd⟩ := balance clean h s
  refine ⟨?_,bd.safe single,bd.monotone,bd.paid⟩
  rw [← eq]
  exact t.aligned x s fit

private def other (e : Event) : Bool := decide (¬ (e == .assign) = true)

private theorem separate (u : List Event) :
    (u.filter other).length + u.count .assign = u.length := by
  rw [Nat.add_comm,List.count_eq_countP,←List.countP_eq_length_filter]
  exact (List.length_eq_countP_add_countP (· == Event.assign)).symm

/-- Each 40-event block contains 23 events other than assignments.
These events cannot pay for any new name in the balance argument. -/
theorem distinct (m : ℕ) (u : List Event) (h : List.Sublist (Strict.blocks m) u) :
    23*m + u.count .assign ≤ u.length := by
  have sub := (h.filter other).length_le
  have exactSize : ((Strict.blocks m).filter other).length = 23*m := by
    clear h sub
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Strict.blocks,List.filter_append,List.length_append,ih]
      change 23 + 23*m = _
      omega
  rw [exactSize] at sub
  exact (Nat.add_le_add_right sub _).trans_eq (separate u)

/-- The output and the name bound refer to the same checked trace.
The input array already owns name zero. This conclusion concerns
the annotation and does not require a layout for the continuation. -/
def Account (p : GraphicCode) (n m : ℕ) (a : Array ℕ) (z : Log (Array Bool)) : Prop :=
  let r := run p (n,a) initial
  r.result.1 = z.1 ∧ r.bank.Unique ∧ r.bank.next ≤ 1 + z.2.count .assign ∧
    23*m + r.bank.next ≤ z.2.length + 1

theorem account {p : GraphicCode} {n m : ℕ} {a : Array ℕ} {C : ℝ}
    {h : Endpoints.Valid n m a} {z : Log (Array Bool)}
    (clean : p.noFill = true) (t : Strict.Outcome p C h z) : Account p n m a z := by
  obtain ⟨e,b⟩ := balance clean t.run initial
  have u := b.paid
  have v := distinct _ _ t.checked
  refine ⟨e,b.safe initial_unique,u,?_⟩
  change (run p (n,a) initial).bank.next ≤ 1 + z.2.count .assign at u
  omega

theorem joint (proof : Strict.Statement) :
    Bounded.Library (ZMod 2) ∧
      ∃ p : GraphicCode, Constants.literals p = [] ∧ p.noFill = true ∧
        (∀ x, p.Defined x ∧ ∃! z, p.Safe x z) ∧
        ∃ C : ℝ, 0 ≤ C ∧
          ∀ (n m : ℕ) (a : Array ℕ) (h : Endpoints.Valid n m a),
            ∃! z, Strict.Outcome p C h z ∧ Account p n m a z := by
  obtain ⟨lib,p,lit,clean,dom,C,pos,ok⟩ := proof
  refine ⟨lib,p,lit,clean,dom,C,pos,?_⟩
  intro n m a h
  obtain ⟨z,r,one⟩ := ok n m a h
  exact ⟨z,⟨r,account clean r⟩,fun y q => one y q.1⟩

end GMP.Execution.Ownership.SafeNames
