import Rank2.Internal.AuditCompile
import Rank2.Internal.AuditDepth
import Rank2.GridSolver

/-! Instantiating the compiler at the affine pencil interface. Every initial
register is an input entry. Every leaf is a bounded integer and m bits. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit

abbrev Address (n p m : ℕ) :=
  (Fin n × Fin p) ⊕ (Fin m × Fin n × Fin 2) ⊕ (Fin m × Fin 2 × Fin p)

def registers (n p m : ℕ) := Fintype.card (Address n p m)

theorem registers_eq (n p m : ℕ) :
    registers n p m = n*p + (m*(n*2) + m*(2*p)) := by simp [registers,Address]

def indices (n p m : ℕ) : Address n p m ≃ Fin (registers n p m) :=
  Fintype.equivFin _

variable {n p m : ℕ} {K : Type}

def readEntry (a : Data n p m K) : Address n p m → K
  | .inl (i,j) => a.1 i j
  | .inr (.inl (l,i,s)) => a.2.1 l i s
  | .inr (.inr (l,s,j)) => a.2.2 l s j

def input (a : Data n p m K) : Fin (registers n p m) → K :=
  readEntry a ∘ (indices n p m).symm

def layout (n p m : ℕ) : Data n p m (Fin (registers n p m)) :=
  (fun i j => indices _ _ _ (.inl (i,j)),
   fun l i s => indices _ _ _ (.inr (.inl (l,i,s))),
   fun l s j => indices _ _ _ (.inr (.inr (l,s,j))))

theorem layout_ok (a : Data n p m K) :
    relabel (input a) (Data n p m) (layout n p m) = a := by
  simp [input,layout,Data,Rect,Mat,relabel,readEntry]

abbrev Report (n p m : ℕ) := Fin (min n p + 1) × Support m

def encode (n p : ℕ) (x : ℕ × Support m) : Report n p m :=
  (⟨min x.1 (min n p),Nat.lt_succ_of_le (min_le_right ..)⟩,x.2)

def decode (x : Report n p m) : ℕ × Support m := (x.1.val,x.2)

theorem decode_encode (n p : ℕ) (x : ℕ × Support m) (h : x.1 ≤ min n p) :
    decode (encode n p x) = x := by simp [decode,encode,min_eq_left h]

abbrev Program (n p m : ℕ) := Tree (Addr (Report n p m)) (registers n p m)

def raw (q : Solver n p m) : Program n p m :=
  (compile q _ (layout n p m)).bind fun _ _ y => .ret (encode n p y)

def bound (q : Solver n p m) (w : ℕ) : Program n p m :=
  (raw q).cut (fun _ => (0,fun _ => false)) w

variable [Field K] [DecidableEq K]

theorem raw_valid (h : K → ℕ) (q : Solver n p m) (a : Data n p m K) :
    Tree.Valid h (raw q) (input a)
      ((q.run h a).bind fun y => Run.pure (encode n p y)) := by
  have hu := compile_sound q h _ (input a) (layout n p m)
  rw [layout_ok] at hu
  apply hu.bind
  intro k e y z he hz
  change z = _ at hz
  rw [hz]
  exact Tree.Valid.ret rfl

theorem bound_valid (h : K → ℕ) (q : Solver n p m) (a : Data n p m K) (w : ℕ)
    (hw : (q.run h a).work ≤ w) :
    Run.Meets ((bound q w).run h (input a)) (encode n p (q.run h a).val)
      (q.run h a).work (q.run h a).peak := by
  have ht := raw_valid h q a
  simp only [Tree.Valid,Within,Run.bind_work,Run.bind_val,Run.bind_peak,
    Run.pure,Nat.add_zero,max_eq_left (Nat.zero_le _)] at ht
  rw [bound,Tree.run_cut _ _ _ _ _ (ht.2.1.trans hw)]
  exact ht

def execute (t : Program n p m) (h : K → ℕ) (a : Data n p m K) : Run (ℕ × Support m) :=
  (t.run h (input a)).bind fun y => Run.pure (decode y)

theorem bound_exec (h : K → ℕ) (q : Solver n p m) (a : Data n p m K) (w : ℕ)
    (hw : (q.run h a).work ≤ w)
    (hr : (q.run h a).val.1 = Pencil.rank a (Support.all m)) :
    Within (execute (bound q w) h a) (q.run h a) := by
  have hl : (q.run h a).val.1 ≤ min n p := by
    rw [hr,Pencil.rank,fracRank]
    exact le_min ((Matrix.rank_le_card_height _).trans (by simp))
      ((Matrix.rank_le_card_width _).trans (by simp))
  obtain ⟨he,hw',hh⟩ := bound_valid h q a w hw
  simpa only [Within,Run.Meets,execute,Run.bind_val,Run.bind_work,Run.bind_peak,
    Run.pure,Nat.add_zero,max_eq_left (Nat.zero_le _),he,decode_encode n p _ hl,
    true_and] using And.intro hw' hh

end Rank2.Audit
