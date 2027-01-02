import NR15.Run.Dive

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Run
open NR53
variable {F X Y Z : Type} [Field F] [DecidableEq F] {I : Type*}
  {x x' : X} {y : Y} {z : Z} {c d b t : ℝ} {k n : ℕ}


namespace Pipe
variable {S : Type}


abbrev Open (S : Type) := Row (S × ℕ) Bool
abbrev Advance (S X : Type) := Row ((S × ℕ) × X) (S × X)
abbrev Deck (S X : Type) := Mem S × X

variable {q : Open S} {g : Advance S X}

def call (q : Open S) : Row (Deck S X × ℕ) Bool :=
  fun a b t => q (a.1.1 a.2,a.2) b t

def put (g : Advance S X) : Row (Deck S X × ℕ) (Deck S X) := fun a b t =>
  ∃ s, g ((a.1.1 a.2,a.2),a.1.2) (s,b.2) t ∧ b.1 = store a.1.1 a.2 s

theorem paid_read {a : I → Z} {d : I → Mem S} {r : I → ℕ} {T : I → ℝ}
    (h : Paid F a d T) (g : Paid F a r T) (b : Budget T) :
    Paid F a (fun i => d i (r i)) T :=
  (h.pair g).seq ((Fixed.var.fst.get Fixed.var.snd).paid _ b)

theorem paid_store {a : I → Z} {d : I → Mem S} {r : I → ℕ} {s : I → S} {T : I → ℝ}
    (h : Paid F a d T) (g : Paid F a r T) (p : Paid F a s T) (b : Budget T) :
    Paid F a (fun i => store (d i) (r i) (s i)) T :=
  ((h.pair g).pair p).seq ((Fixed.var.fst.fst.put Fixed.var.fst.snd Fixed.var.snd).paid _ b)

theorem call_code (u : Bill F q) (bud : ∀ {a b t}, q a b t → 1 ≤ t) : Bill F (X:=Deck S X × ℕ) (call q) := by
  apply Bill.uniform
  intro I a b T w
  have l := Paid.input (F:=F) (a:=a) (T:=T)
  exact ((paid_read l.fst.fst l.snd (fun i => bud (w i))).pair l.snd).seq (u.paid w)

theorem put_code (u : Bill F g) (bud : ∀ {a b t}, g a b t → 1 ≤ t) :
    Bill F (put g) := by
  apply Bill.uniform
  intro I a b T w
  choose s r e using w
  have l := Paid.input (F:=F) (a:=a) (T:=T)
  have k := (((paid_read l.fst.fst l.snd (fun i => bud (r i))).pair l.snd).pair l.fst.snd).seq (u.paid r)
  exact ((paid_store l.fst.fst l.snd k.fst (fun i => bud (r i))).pair k.snd).congr fun i => Prod.ext (e i).symm rfl

def request (q : Open S) (g : Advance S X) : Row (Deck S X × ℕ) (Deck S X) :=
  fun a b t => Dive (call q) (put g) a.2 a.1 b t

theorem request_code (u : Bill F q) (v : Bill F g)
    (pre : ∀ {a b t}, q a b t → 1 ≤ t) (bud : ∀ {a b t}, g a b t → 1 ≤ t) : Bill F (request q g) :=
  (call_code u pre).dive (put_code v bud)

/-- Each invocation outputs one packet, and consumes at most one.
A packet holds a whole batch of marks, including unfilled positions.
The previous answer slot may have any value before an invocation. -/
def Fetch (q : Open S) (g : Advance S X) (n : ℕ) (l r : Mem S) (x : X) (t : ℝ) :=
  ∀ z, Dive (call q) (put g) n (l,z) (r,x) t

variable {l r u : Mem S} {v w : S} {y : X}

theorem Fetch.stable (a : Fetch q g n l r x t) (p : n ≤ k) : r k = l k := by
  have f {d : ℕ} {z z' : Deck S X} {b : ℝ} (w : Dive (call q) (put g) d z z' b)
      (h : d ≤ k) : z'.1 k = z.1 k := by
    induction w with
    | zero => rfl
    | hold _ _ j =>
      obtain ⟨_,_,e⟩ := j
      rw [e,store_other _ _ (by omega)]
    | take _ _ _ j ih =>
      obtain ⟨_,_,e⟩ := j
      rw [e,store_other _ _ (by omega)]
      exact ih (by omega)
  exact f (a x) p

/-- The result is unchanged when dormant higher rows of the deck
are modified. -/
theorem Fetch.outside (a : Fetch q g n l r x t) (p : n ≤ k) (v : S) :
    Fetch q g n (store l k v) (store r k v) x t := by
  let patch := fun e : Deck S X => (store e.1 k v,e.2)
  have f {d : ℕ} {z z' : Deck S X} {b : ℝ} (w : Dive (call q) (put g) d z z' b)
      (h : d ≤ k) : Dive (call q) (put g) d (patch z) (patch z') b := by
    have o {a : Deck S X} {i : ℕ} (z : i < k) : (patch a).1 i = a.1 i :=
      store_other _ _ z.ne
    have e {a b : Deck S X} {i : ℕ} {t : ℝ} (z : i < k) (h : put g (a,i) b t) :
        put g (patch a,i) (patch b) t := by
      obtain ⟨s,c,m⟩ := h
      refine ⟨s,?_,?_⟩
      · simp only [o z]; exact c
      dsimp only [patch]
      rw [m]
      ext j
      by_cases hj : j = k
      · subst j; rw [store_same,store_other _ _ z.ne',store_same]
      simp only [store,ite_eq_right hj]
    induction w with
    | zero => exact .zero _
    | hold m i j =>
      apply Dive.hold m _ (e (by omega) j)
      simp only [call]
      rw [o (by omega)]
      exact i
    | take m i _ j ih =>
      apply Dive.take m _ (ih (by omega)) (e (by omega) j)
      simp only [call]
      rw [o (by omega)]
      exact i
  exact fun z => f (a z) p

end Pipe

end NR15.Run
