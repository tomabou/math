import NR53.InitLabPeriodLocalTime
import NR53.InitLabPeriodExpand
import NR53.WideLabVirtualCost
import NR53.BranchesPaid
import NR53.QuailProgram

/-! A terminal pointer distinguishes an ordinary label, a virtual list, and an archived subtree. The saved directory is shared by all three. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Branched.Rescan.Period
open Finset Front Phys Wedge Wedge.Recover Recovery
open Substitute Substitute.Pool Recovery.Labels
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n D H r m N t k : ℕ} {i j : Fin n} {δ : ℝ}
  {a : Recovery.Book.Argument F} {p₀ : Recovery.Book.Solver F}
  {R : Region} {W : Set ℕ} {v : Mem F}
  {L : Set (Fin n)} {π s : Fin n → ℤ}
  {A : Tagged F (Fin n) (Fin m)} {y : Labels.Name (Recovery.Book F)}
  {z : Upper.EndPoint F} {c w : ℤ}

namespace Gate

section
variable (a : Recovery.Book.Argument F)

def plain := decide (a.1.2.1.2.1 < count a)
def scan := decide (a.1.2.1.2.1 = count a)
def record := a.1.2.2 a.1.2.1.2.2
def originalCount := (record a).1.1
def axes : Ids := ((record a).1.2.1,(record a).2.2.1.1)
def resume : Recovery.Book.Argument F :=
  ((((record a).1.2.1,originalCount a),(record a).2.2.2.2.2 0,a.1.2.2),a.2)

def answer (p : Recovery.Book.Solver F) :=
  if plain a then Labels.terminal a
  else if scan a then Recover.Virtual.reply (originalCount a) (axes a) a.2
  else truncateIds (originalCount a) (p.run (resume a)).1

def permits (δ : ℝ) (t : ℝ) :=
  if plain a then True
  else if scan a then ((axes a).1:ℝ) ≤ t
  else (originalCount a:ℝ) ≤ t ∧ ∃ R : Region, ∃ goal, Recovery.Book.Serves (resume a) R goal ∧
    R.time δ ≤ t

structure Admitted (δ : ℝ) (p : Recovery.Book.Solver F) (z : Upper.EndPoint F) : Prop where
  positive : 1 ≤ z.bill
  tag : branch z.raw = false
  result : z.result = answer z.raw p
  bounded : permits z.raw δ z.bill

variable {f : X → Recovery.Book.Argument F}

theorem fixed_plain (g : Fixed F f) : Fixed F (fun i => plain (f i)) :=
  g.fst.snd.fst.snd.fst.lt g.fst.fst.snd

theorem fixed_scan (g : Fixed F f) : Fixed F (fun i => scan (f i)) :=
  g.fst.snd.fst.snd.fst.eq g.fst.fst.snd

theorem fixed_record (g : Fixed F f) : Fixed F (fun i => record (f i)) :=
  g.fst.snd.snd.get g.fst.snd.fst.snd.snd

theorem fixed_axes (g : Fixed F f) : Fixed F (fun i => axes (f i)) :=
  (fixed_record g).fst.snd.fst.pair (fixed_record g).snd.snd.fst.fst

theorem fixed_resume (g : Fixed F f) : Fixed F (fun i => resume (f i)) := by
  have r := fixed_record g
  exact ((r.fst.snd.fst.pair r.fst.fst).pair
    ((r.snd.snd.snd.snd.snd.get (.num 0)).pair g.fst.snd.snd)).pair g.snd

end

/-! A single terminal program charges the scalar terminal, a scan of the virtual support, or the small-tree call and explicit originalCount mask. -/
theorem pay_resume (f : I → Recovery.Book.Argument F) (b : Budget T)
    {C : ℕ} (q : Recovery.Book.HandlesTime δ p₀ C)
    (h : ∀ i, (originalCount (f i):ℝ) ≤ T i ∧ ∃ R : Region, ∃ goal,
      Recovery.Book.Serves (resume (f i)) R goal ∧ R.time δ ≤ T i) :
    Paid F f (fun i => truncateIds (originalCount (f i)) (p₀.run (resume (f i))).1) T := by
  have p : Paid F (fun i => resume (f i)) (fun i => (p₀.run (resume (f i))).1) T := by
    refine ⟨p₀,C,fun i => ⟨rfl,?_⟩⟩
    obtain ⟨R,c,t,l⟩ := (h i).2
    exact (q _ _ _ t).2.trans (mul_le_mul_of_nonneg_left l (by positivity))
  have a := Fixed.var (F:=F) (X:=Recovery.Book.Argument F)
  exact (((fixed_record a).fst.fst.paid f b).pair
    (((fixed_resume a).paid f b).seq p)).seq
    (pay_truncate _ _ b (fun i => (h i).1))

theorem pay_list (f : I → Recovery.Book.Argument F) (b : Budget T)
    (h : ∀ i, ((axes (f i)).1:ℝ) ≤ T i) :
    Paid F f (fun i => Recover.Virtual.reply (originalCount (f i)) (axes (f i)) (f i).2) T := by
  have a := Fixed.var (F:=F) (X:=Recovery.Book.Argument F)
  have c := (fixed_record a).fst.fst.pair ((fixed_axes a).pair a.snd)
  exact (c.paid f b).seq (Recover.Virtual.paid_reply _ _ _ b h)

theorem pay_other (f : I → Recovery.Book.Argument F) (b : Budget T)
    {C : ℕ} (q : Recovery.Book.HandlesTime δ p₀ C)
    (h : ∀ i, permits (f i) δ (T i)) (u : ∀ i, plain (f i) ≠ true) :
    Paid F f (fun i => answer (f i) p₀) T := by
  have a := Fixed.var (F:=F) (X:=Recovery.Book.Argument F)
  apply Paid.split (p:=fun i => scan (f i)) b ((fixed_scan a).paid f b)
  · let J := {i // scan (f i) = true}
    have g : Budget (fun i : J => T i) := fun i => b i
    refine (pay_list (fun i : J => f i) g ?_).congr ?_
    · intro i
      simpa only [permits,ite_eq_right (u i),ite_eq_left i.property] using h i
    intro i
    rw [answer,ite_eq_right (u i),ite_eq_left i.property]
  let J := {i // scan (f i) ≠ true}
  have g : Budget (fun i : J => T i) := fun i => b i
  refine (pay_resume (fun i : J => f i) g q ?_).congr ?_
  · intro i
    simpa only [permits,ite_eq_right (u i),ite_eq_right i.property] using h i
  intro i
  rw [answer,ite_eq_right (u i),ite_eq_right i.property]

theorem pay (z : I → Upper.EndPoint F) {C : ℕ}
    (q : Recovery.Book.HandlesTime δ p₀ C) (h : ∀ i, Admitted δ p₀ (z i)) :
    Paid F (fun i => (z i).raw) (fun i => (z i).result) (fun i => (z i).bill) := by
  have b : Budget (fun i => (z i).bill) := fun i => (h i).positive
  have a := Fixed.var (F:=F) (X:=Recovery.Book.Argument F)
  apply Paid.split (p:=fun i => plain (z i).raw) b ((fixed_plain a).paid _ b)
  · let J := {i // plain (z i).raw = true}
    have g : Budget (fun i : J => (z i).bill) := fun i => b i
    refine (Labels.fixed_terminal.paid (fun i : J => (z i).raw) g).congr ?_
    intro i
    rw [(h _).result,answer,ite_eq_left i.property]
  let J := {i // plain (z i).raw ≠ true}
  have g : Budget (fun i : J => (z i).bill) := fun i => b i
  exact (pay_other (fun i : J => (z i).raw) g q (fun i => (h i).bounded)
    (fun i => i.property)).congr fun i => (h i).result.symm

end Gate

/-! The proofs quantify over adaptive queries. Each query at an internal node points only to a certified child or a paid terminal. -/
section
open Recovery.Pins
variable {β : ℝ} {x : Upper.Entry F}

section

structure Chargeable (x : Upper.Entry F) (β : ℝ) : Prop where
  fit : x.Fit
  loaded : x.Loaded
  positive : 0 ≤ β
  tag : branch x.raw = true

def Offers (δ : ℝ) (p₀ : Recovery.Book.Solver F) (β : ℝ) (x : Upper.Entry F)
    (g : Upper.Entry F → Prop) :=
  ∀ i v, Pins.test x.c i v →
    (∃ t, g t ∧ x.Relay i v t) ∨ (∃ k, Gate.Admitted δ p₀ k ∧ x.Strike i v k β)

inductive CertifiedPage (δ : ℝ) (p₀ : Recovery.Book.Solver F) (β : ℝ) : Upper.Entry F → Prop
  | node {x : Upper.Entry F} (account : Chargeable x β)
      (g : Upper.Entry F → Prop) (link : Offers δ p₀ β x g)
      (prev : ∀ y, g y → CertifiedPage δ p₀ β y) :
      CertifiedPage δ p₀ β x

namespace CertifiedPage
variable (c : CertifiedPage δ p₀ β x)

theorem account (c : CertifiedPage δ p₀ β x) : Chargeable x β := by
  cases c with
  | node a _ _ _ => exact a

theorem next (c : CertifiedPage δ p₀ β x) : Offers δ p₀ β x (CertifiedPage δ p₀ β) := by
  cases c with
  | node _ g l d =>
    intro i v h
    rcases l i v h with ⟨t,u,r⟩|w
    · exact .inl ⟨t,d _ u,r⟩
    exact .inr w

theorem install (b : Chargeable x β) (l : Offers δ p₀ β x (CertifiedPage δ p₀ β)) :
    CertifiedPage δ p₀ β x :=
  .node b _ l (fun _ h => h)

abbrev Inside (δ : ℝ) (p₀ : Recovery.Book.Solver F) :=
  {y : Upper.Entry F × ℝ // CertifiedPage δ p₀ y.2 y.1}

abbrev Outside (δ : ℝ) (p₀ : Recovery.Book.Solver F) :=
  {y : Upper.EndPoint F // Gate.Admitted δ p₀ y}

def inside (i : Inside δ p₀) := i.val.1
def tariff (i : Inside δ p₀) := i.val.2
def outside (i : Outside δ p₀) := i.val

theorem network (δ : ℝ) (p₀ : Recovery.Book.Solver F) :
    Upper.Linked (inside (δ:=δ) (p₀:=p₀)) (outside (δ:=δ) (p₀:=p₀)) tariff := by
  intro y j v q
  rcases y.property.next _ _ q with ⟨t,b,r⟩|⟨t,b,r⟩
  · exact .inl ⟨⟨(t,y.val.2),b⟩,rfl,r⟩
  exact .inr ⟨⟨t,b⟩,r⟩

theorem opened {C : ℕ} (q : Recovery.Book.HandlesTime δ p₀ C) :
    Upper.Opened (inside (δ:=δ) (p₀:=p₀)) (outside (δ:=δ) (p₀:=p₀)) := by
  refine ⟨fun i => i.property.account.fit,
    Gate.pay _ q (fun i => i.property),fun i => i.property.positive,
    branch,?_,fun i => i.property.account.tag,fun i => i.property.tag⟩
  exact (Fixed.var (F:=F) (X:=Recovery.Book.Argument F)).fst.snd.fst.fst

def Solves (δ : ℝ) (p₀ p : Recovery.Book.Solver F) (C : ℕ) :=
  ∀ {x β}, CertifiedPage δ p₀ β x → x.claim (p.run x.raw).1 ∧
    ((p.run x.raw).2:ℝ) ≤ C*x.elapsed (9/4+δ) β (p.run x.raw).1

theorem program (e : 0 < δ) {C : ℕ} (q : Recovery.Book.HandlesTime δ p₀ C) :
    ∃ (p : Recovery.Book.Solver F) (K : ℕ), Solves δ p₀ p K := by
  have o := opened q
  obtain ⟨p,K,w⟩ := (network δ p₀).program o e (fun i => i.property.account.positive)
    (Upper.preparation _ o.fit (fun i => i.property.account.loaded))
  refine ⟨p,K,?_⟩
  intro x β c
  obtain ⟨v,⟨g,s,t⟩,_⟩ := w ⟨(x,β),c⟩
  change p.run x.raw = v at g
  rw [g]
  exact ⟨s,t⟩

end CertifiedPage

end

/-! A served shelf answers all legal tests through its saved pointer. Its dimension and remaining depth are inherited by the actual upper call. -/
section

def RepliesAt (δ : ℝ) (p₀ : Recovery.Book.Solver F) (β : ℝ)
    (N D r : ℕ) (a : Recovery.Book.Argument F) (claim : Labels.Return F → Prop) :=
  (∃ t : Upper.Entry F, CertifiedPage δ p₀ β t ∧ t.raw = a ∧ t.depth ≤ D ∧
    t.width ≤ N ∧ t.prepaid = 0 ∧ t.rows ≤ r ∧ ∀ o, t.claim o → claim o) ∨
  (∃ z : Upper.EndPoint F, Gate.Admitted δ p₀ z ∧ z.raw = a ∧
    z.bill ≤ (N:ℝ)+(r:ℝ)*N*β ∧ claim z.result)

def Served (δ : ℝ) (p₀ : Recovery.Book.Solver F) (β : ℝ)
    (N D r : ℕ) (y : Labels.Name (Recovery.Book F))
    (A : Tagged F (Fin n) (Fin m)) (j : Fin n) (L : Set (Fin n)) (π s : Fin n → ℤ) :=
  ∀ (v : Mem F) w c, Recover.Query π s j L w c (atN n v) →
    RepliesAt δ p₀ β N D r (y,v) (Recovery.Book.responseTo A j v)

variable {i₀ : x.V} {claim : Labels.Return F → Prop}

theorem RepliesAt.step
    (v : RepliesAt δ p₀ β N D r a claim) (z : Mem F)
    (f : a = x.slot i₀ z) (d : D < x.depth) (h : N = x.width)
    (u : Labels.initial a = Labels.initial x.raw) (b : Labels.count a = Labels.count x.raw)
    (r₀ : r = x.amount i₀) (g : ∀ o, claim o → Pins.returned x.c i₀ z o) :
    (∃ t, CertifiedPage δ p₀ β t ∧ x.Relay i₀ z t) ∨
      (∃ k, Gate.Admitted δ p₀ k ∧ x.Strike i₀ z k β) := by
  rcases v with ⟨t,p,e,y,l,c,m,k⟩|⟨t,p,e,y,k⟩
  · exact .inl ⟨t,p,e.trans f,y.trans_lt d,(congrArg Labels.initial e).trans u,
      (congrArg Labels.count e).trans b,l.trans_eq h,c,m.trans_eq r₀,fun o a => g _ (k _ a)⟩
  exact .inr ⟨t,p,e.trans f,(congrArg Labels.count e).trans b,by rwa [h,r₀] at y,g _ k⟩

theorem RepliesAt.endpoint
    (z : Labels.Return F) (h : 1 ≤ (N:ℝ)+(r:ℝ)*N*β) (b : branch a = false)
    (e : z = Gate.answer a p₀)
    (v : Gate.permits a δ ((N:ℝ)+(r:ℝ)*N*β)) (q : claim z) :
    RepliesAt δ p₀ β N D r a claim :=
  .inr ⟨⟨a,z,(N:ℝ)+(r:ℝ)*N*β⟩,⟨h,b,e,v⟩,rfl,le_rfl,q⟩

end

/-! Ordinary and virtual terminal records perform the physical decoding required to answer all admissible tests. -/
section

theorem width_covered (b : 0 ≤ β) (N r : ℕ) : (N:ℝ) ≤ N+(r:ℝ)*N*β :=
  le_add_of_nonneg_right (by positivity)

theorem width_paid (h : 0 < N) (b : 0 ≤ β) (r : ℕ) : 1 ≤ (N:ℝ)+(r:ℝ)*N*β :=
  (Nat.one_le_cast.mpr h).trans (width_covered b _ _)

namespace Gate

def entry (base : Recovery.Page F) (m : ℕ) (list : Ids) (ptr : Pointer) : Recovery.Page F :=
  ((m,list.1,false),base.2.1,(list.2,base.2.2.1.2),base.2.2.2.1,
    base.2.2.2.2.1,fun _ => ptr)

theorem fixed_entry {u : X → Recovery.Page F} {m : X → ℕ} {l : X → Ids} {p : X → Pointer}
    (b : Fixed F u) (q : Fixed F m) (h : Fixed F l) (t : Fixed F p) :
    Fixed F (fun x => entry (u x) (m x) (l x) (p x)) :=
  (q.pair (h.fst.pair (.bit false))).pair (b.snd.fst.pair
    ((h.snd.pair b.snd.snd.fst.snd).pair
      (b.snd.snd.snd.fst.pair (b.snd.snd.snd.snd.fst.pair t.empty))))

end Gate

theorem Served.virtual_list (h : 0 < N) (b : 0 ≤ β)
    (g : y.1.2 = m+n)
    (ptr : y.2.1 = (false,m+n,t)) (l : Ids)
    (names : NR53.Names l (fun i : ↥L => i.val.val))
    (len : l.1 ≤ N) {o : Recovery.Page F} {d : Pointer}
    (record : y.2.2 t = Gate.entry o m l d) :
    Served δ p₀ β N D r y (Recover.Virtual.tagged F m π s j L) j L π s := by
  intro v w c q
  have e : Gate.plain (y,v) ≠ true := by simp [Gate.plain,Labels.count,ptr,g]
  have u : Gate.scan (y,v) = true := by simp [Gate.scan,Labels.count,ptr,g]
  have f : Gate.originalCount (y,v) = m := by
    simp [Gate.originalCount,Gate.record,ptr,record,Gate.entry]
  have a : Gate.axes (y,v) = l := by
    simp [Gate.axes,Gate.record,ptr,record,Gate.entry]
  refine RepliesAt.endpoint (Recover.Virtual.reply m l v) (width_paid h b r)
    (congrArg Prod.fst ptr) ?_ ?_ (Recover.Virtual.answer q names m)
  · rw [Gate.answer,ite_eq_right e,ite_eq_left u,f,a]
  rw [Gate.permits,ite_eq_right e,ite_eq_left u,a]
  exact (Nat.cast_le.mpr len).trans (width_covered b N r)

end

end

end NR53.Branched.Rescan.Period
