import NR53.ShortLane
import UMP.HIReducedTipWalls

/-! Store a scalar record at each new bud, with the tip and the
two internal neighbours. A later pivot preserves the complete tip row or
column, even at addresses that have left the live search pool. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.HI
open UMP.HI UMP.HI.Config Finset
variable {V F : Type} [DecidableEq V] [Field F] {d : Step2 V}
  {s t : UMP.HI.State V F} {e : V → ℕ} {c : Config V}
  {x y z b : V} {A : V → V → F} {G : Grid F}

abbrev Ticket := ℕ × ℕ × ℕ × ℕ
abbrev Ledger := Mem Ticket
def inactive : Ticket := (0,0,0,0)

def logPin (p : Pin) (v : ℕ) (w : Ledger) :=
  store (store w p.2.1.2 inactive) p.2.1.1 (p.2.1.2+1,p.1.1,p.1.2,v)

structure Accounts (e : V → ℕ) (s : UMP.HI.State V F) (w : Ledger) : Prop where
  pair : ∀ q ∈ s.dummy, (w (e q.2)).1 = e q.1+1 ∧ (w (e q.1)).1 = 0
  small : ∀ q ∈ s.dummy, ∀ x, Adj s.A q.1 x →
    x = q.2 ∨ e x = (w (e q.2)).2.2.1 ∨ e x = (w (e q.2)).2.2.2

variable {w : Ledger}

omit [DecidableEq V] in
theorem Accounts.same (h : Accounts e s w) (pairs : t.dummy = s.dummy)
    (a : t.A = s.A) : Accounts e t w := by
  constructor
  · rw [pairs]; exact h.pair
  · rw [pairs,a]; exact h.small

omit [DecidableEq V] in
theorem log_away (f : Function.Injective e) (h : d.old x) :
    logPin (pin e d) (e y) w (e x) = w (e x) := by
  simp only [logPin,pin,store_other _ _ (f.ne h.1),store_other _ _ (f.ne h.2)]

theorem Accounts.add (h : Accounts e s w) (f : Function.Injective e)
    (walls : TipWalls s) (paths : TipPaths s)
    (whole : ∀ i j, s.block i = s.block j → d.inside i = d.inside j)
    (valid : d.Valid c.base s.A) (two : d.Two s.A d.g z)
    (pairs : t.dummy = insert (d.tip,d.bud) s.dummy) (num : t.A = d.after s.A) :
    Accounts e t (logPin (pin e d) (e z) w) := by
  have ne : d.tip ≠ d.bud := by
    intro m
    have eq := valid.sideT.symm.trans ((congrArg c.base m).trans valid.sideB)
    cases e : d.tipRow <;> simp [e] at eq
  constructor
  · rw [pairs]
    intro q m
    rcases mem_insert.mp m with rfl|old
    · simp [logPin,pin,inactive,store_other _ _ (f.ne ne)]
    · have a := walls.own q old
      rw [log_away f (valid.old_of_adj a),log_away f (valid.old_of_adj a.symm)]
      exact h.pair _ old
  · rw [pairs,num]
    intro q m y hit
    rcases mem_insert.mp m with rfl|old
    · change Adj (d.after s.A) d.tip y at hit
      by_cases b : y = d.bud
      · exact .inl b
      have o : d.old y := ⟨b,fun l => valid.preserved.flip hit (congrArg _ l.symm)⟩
      obtain ⟨i,a⟩ := (valid.tip o).mp hit
      rcases two y o i a.symm with rfl|rfl <;> simp [logPin,pin]
    · have a := walls.own q old
      have g := (paths q old).2.1
      obtain ⟨p,r⟩ := valid.protect (valid.old_of_adj a) (fun x l => whole _ _ (g x l)) y
      rw [Adj,p,r] at hit
      rw [log_away f (valid.old_of_adj a.symm)]
      exact h.small _ old _ hit

variable [DecidableEq F] {X : Type}
omit [DecidableEq V] in
theorem fixed_logPin : Fixed F (fun u : (Pin × ℕ) × Ledger => logPin u.1.1 u.1.2 u.2) := by
  have z := Fixed.var (F := F) (X := (Pin × ℕ) × Ledger)
  have t := Fixed.num (F := F) (X := (Pin × ℕ) × Ledger) 0
  have p := z.fst.fst
  have a := z.snd.put p.snd.fst.snd (t.pair (t.pair (t.pair t)))
  exact a.put p.snd.fst.fst ((p.snd.fst.snd.inc (.num 1)).pair
    (p.fst.fst.pair (p.fst.snd.pair z.fst.snd)))

/-- Unlike active scan slots this list also retains every retired basic bud. -/
def WideLane (e : V → ℕ) (c : Config V) (s : UMP.HI.State V F) (l : Ids) :=
  ∀ x, x ∈ c.roots ∨ x ∈ c.input ∨ (∃ q ∈ s.dummy, q.2 = x) →
    c.base x = true → visits l (e x)

omit [DecidableEq V] [Field F] [DecidableEq F] in
theorem WideLane.same {l : Ids} (h : WideLane e c s l) (u : t.dummy = s.dummy) :
    WideLane e c t l := by
  unfold WideLane
  rw [u]
  exact h

omit [DecidableEq F] in
theorem WideLane.more {l : Ids} (h : WideLane e c s l) (v : d.Valid c.base s.A)
    (u : t.dummy = insert (d.tip,d.bud) s.dummy) :
    WideLane e c t (extendLane (pin e d) l) := by
  intro x m a
  have b : visits l (e x) ∨ x = d.bud := by
    rw [u] at m
    rcases m with z|z|⟨q,hq,rfl⟩
    · exact .inl (h _ (.inl z) a)
    · exact .inl (h _ (.inr (.inl z)) a)
    · rcases mem_insert.mp hq with rfl|old
      · exact .inr rfl
      · exact .inl (h _ (.inr (.inr ⟨_,old,rfl⟩)) a)
  cases o : d.tipRow
  · simp only [extendLane,pin,o,Bool.false_eq_true,ite_false,visits_push]
    exact b.imp_right (congrArg e)
  · simp only [extendLane,pin,o,ite_true]
    exact b.resolve_right (fun z => by rw [z,v.sideB,o] at a;contradiction)

end NR53.Ordinary.HI
