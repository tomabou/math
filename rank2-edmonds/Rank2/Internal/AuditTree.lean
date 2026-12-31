import Rank2.Machine
import Mathlib.Data.Fin.Tuple.Basic

/-! A semantic audit of nonuniformity.

Once the input shape is fixed all control depending on scalars can be
expressed by a finite tree using just field registers. A leaf may only
refer to registers already present. In particular, when the output wire
is a rank and a support, each leaf gives a fixed rank and a fixed support.
The size of the whole tree is distinct from the work along a branch. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit
open Run

variable {A B C : Wire} {n k : ℕ} {K L U : Type}

def relabel (f : K → L) : (A : Wire) → A K → A L
  | .field,x => f x
  | .fixed _,x => x
  | .prod A B,x => (relabel f A x.1,relabel f B x.2)
  | .table _ A,x => fun i => relabel f A (x i)

@[simp] theorem relabel_id (A : Wire) (x : A K) : relabel id A x = x := by
  induction A <;> simp [relabel, *]

theorem relabel_comp (f : K → L) (g : L → U) (A : Wire) (x : A K) :
    relabel g A (relabel f A x) = relabel (g ∘ f) A x := by
  induction A <;> simp [relabel, *]

theorem relabel_update {I : Type} [DecidableEq I] (f : K → L) (x : I → A K) (i : I) (b : A K) :
    relabel f (Table I A) (Function.update x i b) =
      Function.update (relabel f (Table I A) x) i (relabel f A b) := by
  funext j
  by_cases hij : j = i <;> simp [relabel,hij]

/-- Only registers 0, …, n−1 are available at a node indexed by n.
A zero test selects a branch. A division uses the checked Arith.eval
convention, costing two primitive operations. -/
inductive Tree (B : Wire) : ℕ → Type where
  | ret {n : ℕ} (y : B (Fin n)) : Tree B n
  | literal {n : ℕ} (one : Bool) (next : Tree B (n+1)) : Tree B n
  | binary {n : ℕ} (o : Arith) (left right : Fin n) (next : Tree B (n+1)) : Tree B n
  | split {n : ℕ} (i : Fin n) (yes no : Tree B n) : Tree B n

def Within {V : Type} (r s : Run V) : Prop := Meets r s.val s.work s.peak

namespace Within

variable {V W : Type} {r s u : Run V}

theorem self (r : Run V) : Within r r := ⟨rfl,le_rfl,le_rfl⟩

theorem trans (hr : Within r s) (hs : Within s u) : Within r u :=
  ⟨hr.1.trans hs.1,hr.2.1.trans hs.2.1,hr.2.2.trans hs.2.2⟩

theorem ret {x : V} (he : x = r.val) : Within (Run.pure x) r :=
  ⟨he,Nat.zero_le _,Nat.zero_le _⟩

theorem bind {f g : V → Run W} (hr : Within r s) (hh : Within (f s.val) (g s.val)) :
    Within (r.bind f) (s.bind g) :=
  Meets.bind hr hh

theorem skip {f : V → Run W} : Within (f r.val) (r.bind f) :=
  ⟨rfl,Nat.le_add_left ..,le_max_right ..⟩

theorem assoc {U : Type} (u : Run V) (v : V → Run W) (w : W → Run U) :
    (u.bind v).bind w = u.bind (fun a => (v a).bind w) := by
  simp only [Run.bind,add_assoc,max_assoc]

end Within

namespace Tree

def attach (z : K) (x : Fin n → K) : Fin (n+1) → K := Fin.cons z x

@[simp] theorem attach_zero (z : K) (x : Fin n → K) : attach z x 0 = z := rfl
@[simp] theorem attach_succ (z : K) (x : Fin n → K) (i : Fin n) :
    attach z x i.succ = x i := Fin.cons_succ _ _ _

@[simp] theorem attach_tail (z : K) (x : Fin n → K) : (attach z x) ∘ Fin.succ = x :=
  funext (attach_succ z x)

variable [Field K] [DecidableEq K]

def run (h : K → ℕ) : {n : ℕ} → Tree B n → (Fin n → K) → Run (B K)
  | _,.ret y,x => Run.pure (relabel x B y)
  | _,.literal b q,x =>
    let z : K := if b then 1 else 0
    (Run.step z 1 (h z)).bind fun t => run h q (attach t x)
  | _,.binary o i j q,x =>
    let z := o.eval (x i) (x j)
    (Run.step z o.cost (h z)).bind fun t => run h q (attach t x)
  | _,.split i p q,x =>
    (Run.step (decide (x i = 0))).bind fun b => if b then run h p x else run h q x

def bind : {n : ℕ} → Tree B n →
    (∀ k, (Fin n → Fin k) → B (Fin k) → Tree C k) → Tree C n
  | _,.ret y,F => F _ id y
  | _,.literal b q,F => .literal b (bind q fun k e y => F k (e ∘ Fin.succ) y)
  | _,.binary o i j q,F => .binary o i j (bind q fun k e y => F k (e ∘ Fin.succ) y)
  | _,.split i p q,F => .split i (bind p F) (bind q F)

def Valid (h : K → ℕ) (p : Tree B n) (x : Fin n → K) (r : Run (B K)) : Prop :=
  Within (p.run h x) r

variable {h : K → ℕ} {x : Fin n → K} {p : Tree B n} {r : Run (B K)}

theorem Valid.trans {s : Run (B K)} (hp : Valid h p x r) (hr : Within r s) : Valid h p x s :=
  Within.trans hp hr

theorem Valid.ret {y : B (Fin n)} (he : relabel x B y = r.val) :
    Valid h (.ret y) x r := Within.ret he

theorem valid_bind (p : Tree B n) (x : Fin n → K)
    (F : ∀ k, (Fin n → Fin k) → B (Fin k) → Tree C k) (f : B K → Run (C K))
    (hf : ∀ k e y z, y ∘ e = x → relabel y B z = (p.run h x).val →
      Valid h (F k e z) y (f (p.run h x).val)) :
    Valid h (p.bind F) x ((p.run h x).bind f) := by
  induction p with
  | ret z =>
    exact (hf _ id x z rfl rfl).trans Within.skip
  | literal b q ih =>
    unfold Valid
    rw [run,bind,run,Within.assoc]
    apply Within.bind (Within.self _)
    exact ih _ _ (fun k e y v he => hf k _ y v (by rw [←Function.comp_assoc,he,attach_tail]))
  | binary o i j q ih =>
    unfold Valid
    rw [run,bind,run,Within.assoc]
    apply Within.bind (Within.self _)
    exact ih _ _ (fun k e y v he => hf k _ y v (by rw [←Function.comp_assoc,he,attach_tail]))
  | split i p q ip iq =>
    unfold Valid
    rw [run,bind,run,Within.assoc]
    apply Within.bind (Within.self _)
    split
    · next he =>
      change decide (x i = 0) = true at he
      exact ip x F (by simpa only [run,Run.bind,Run.step,he,ite_true] using hf)
    · next he =>
      change ¬decide (x i = 0) = true at he
      exact iq x F (by simpa only [run,Run.bind,Run.step,he,Bool.false_eq_true,ite_false] using hf)

theorem Valid.bind (hp : Valid h p x r)
    {F : ∀ k, (Fin n → Fin k) → B (Fin k) → Tree C k} {f : B K → Run (C K)}
    (hf : ∀ k e y z, y ∘ e = x → relabel y B z = r.val → Valid h (F k e z) y (f r.val)) :
    Valid h (p.bind F) x (r.bind f) := by
  refine (valid_bind p x F f ?_).trans (Within.bind hp (Within.self _))
  rw [hp.1]
  exact hf

end Tree
end Rank2.Audit
