import GMP.Near.Radix.Permutation
import GMP.Shell.Fill

/-!
# Four scalar digits with a common bound

The same stable radix routine orders occurrences, entrance and exit
events, and static registrations. The payload is never copied.
-/

namespace GMP.Near.Radix

open GMP.Cost GMP.Shell GMP.Reduction.ArrayCode

abbrev Key := ℕ × ℕ × ℕ × ℕ

def Fits (B : ℕ) (v : Key) := v.1 < B ∧ v.2.1 < B ∧ v.2.2.1 < B ∧ v.2.2.2 < B

def Before (a b : Key) :=
  a.1 < b.1 ∨ a.1 = b.1 ∧
   (a.2.1 < b.2.1 ∨ a.2.1 = b.2.1 ∧
    (a.2.2.1 < b.2.2.1 ∨ a.2.2.1 = b.2.2.1 ∧ a.2.2.2 ≤ b.2.2.2))

structure Sorted (n : ℕ) (key : ℕ → Key) (a : Array ℕ) : Prop extends Permutation n a where
  order : ∀ i j, i ≤ j → j < n → Before (key (load a i)) (key (load a j))

def project (p : Key → ℕ) (f : Generator Key) (i : ℕ) :=
  Cost.bind (f i) fun k => ret (p k)

def sort (n B : ℕ) (f : Generator Key) :=
  Cost.bind (tabulate n ret) fun a =>
  Cost.bind (pass (project (·.2.2.2) f) a B) fun b =>
  Cost.bind (pass (project (·.2.2.1) f) b B) fun c =>
  Cost.bind (pass (project (·.2.1) f) c B) fun d =>
  pass (project (·.1) f) d B

section Syntax

variable {E F : Type} [Field F] [DecidableEq F] {n B : E → ℕ}
  {f : E → Generator Key} {p : Key → ℕ}

theorem checkedPassWith (hp : View F p) (hb : View F B) (hf : Reads F f) :
    Checked F (fun z : E × Array ℕ => keep z.1 (pass (project p (f z.1)) z.2 (B z.1))) := by
  have functor : ReadDigit F (fun z : E × Array ℕ => project p (f z.1)) := by
    unfold ReadDigit project
    apply letExpr
    · exact .input (.pair (.fst (.fst .arg)) (.snd .arg)) hf
    exact .value .index (.comp (.snd .arg) hp)
  exact .output (checkedPass functor (.snd .arg) (.comp (.fst .arg) hb)) (.split .fst .arg)

theorem checkedSort (hn : View F n) (hb : View F B) (hf : Reads F f) :
    Checked F (fun x => keep x (sort (n x) (B x) (f x))) := by
  have first := checkedTabulate (f := fun _ : E => ret)
    (show ReadDigit F (fun _ : E => ret) from Expr.value .index (.snd .arg)) hn
  have a := checkedPassWith (.snd (.snd (.snd .arg))) hb hf
  have b := checkedPassWith (.fst (.snd (.snd .arg))) hb hf
  have c := checkedPassWith (.fst (.snd .arg)) hb hf
  have d := checkedPassWith (.fst .arg) hb hf
  have finished := checkedFour (start := fun x => tabulate (n x) ret)
    (p := fun x a => pass (project (·.2.2.2) (f x)) a (B x))
    (q := fun x a => pass (project (·.2.2.1) (f x)) a (B x))
    (r := fun x a => pass (project (·.2.1) (f x)) a (B x))
    (s := fun x a => pass (project (·.1) (f x)) a (B x))
    first a b c d
  simpa only [four,sort] using finished

end Syntax

variable {n B c : ℕ} {f : Generator Key} {key : ℕ → Key} {a : Array ℕ} {r : Relation}

theorem Before.refl (x : Key) : Before x x := .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,le_rfl⟩⟩⟩

theorem Ordered.project (h : Ordered n r a) (p : Key → ℕ)
    (fits : ∀ i < n, p (key i) < B)
    (spec : ∀ i < n, (f i).1 = key i ∧ (f i).2 ≤ c) :
    let z := GMP.Reduction.ArrayCode.pass (Radix.project p f) a B
    Ordered n (priority (fun i => p (key i)) r) z.1 ∧ z.2 ≤ 15+11*B+n*(2*(c+1)+26) := by
  apply h.pass fits
  intro i hi
  obtain ⟨eq,price⟩ := spec i hi
  simp only [Radix.project,Cost.bind,ret,eq]
  exact ⟨trivial,by omega⟩

private theorem finish_order
    (h : Ordered n (priority (fun i => (key i).1)
      (priority (fun i => (key i).2.1) (priority (fun i => (key i).2.2.1)
        (priority (fun i => (key i).2.2.2) (· < ·))))) a) : Sorted n key a := by
  refine ⟨h.perm,?_⟩
  intro i j le hj
  rcases le.eq_or_lt with rfl|lt
  · exact Before.refl _
  have v := h.lt lt hj
  simp only [priority] at v
  unfold Before
  omega

private theorem finish_cost {t u v w y : ℕ}
    (a : t ≤ 3+n*7) (b : u ≤ 15+11*B+n*(2*(c+1)+26))
    (d : v ≤ 15+11*B+n*(2*(c+1)+26)) (e : w ≤ 15+11*B+n*(2*(c+1)+26))
    (z : y ≤ 15+11*B+n*(2*(c+1)+26)) :
    t+(u+(v+(w+y+1)+1)+1)+1 ≤ 67+44*B+n*(8*c+119) := by
  rw [show 8*c+119 = 4*(2*(c+1)+26)+7 by omega,Nat.mul_add n (4*_),Nat.mul_left_comm n 4]
  omega

private def Composes (n B c : ℕ) (key : ℕ → Key) (pick : Key → ℕ)
    (f : Array ℕ → Run (Array ℕ)) :=
  ∀ r a, Ordered n r a →
    Ordered n (priority (fun i => pick (key i)) r) (f a).1 ∧
      (f a).2 ≤ 15+11*B+n*(2*(c+1)+26)

private theorem accumulate (init : Run (Array ℕ)) (p q r s : Array ℕ → Run (Array ℕ))
    (h : Ordered n (· < ·) init.1 ∧ init.2 ≤ 3+n*7)
    (hp : Composes n B c key (·.2.2.2) p) (hq : Composes n B c key (·.2.2.1) q)
    (hr : Composes n B c key (·.2.1) r) (hs : Composes n B c key (·.1) s) :
    let z := Cost.bind init fun a => Cost.bind (p a) fun b =>
      Cost.bind (q b) fun u => Cost.bind (r u) s
    Sorted n key z.1 ∧ z.2 ≤ 67+44*B+n*(8*c+119) := by
  obtain ⟨b,cb⟩ := hp _ _ h.1
  obtain ⟨d,cd⟩ := hq _ _ b
  obtain ⟨e,ce⟩ := hr _ _ d
  obtain ⟨z,cz⟩ := hs _ _ e
  exact ⟨finish_order z,finish_cost h.2 cb cd ce cz⟩

theorem sort_spec (fit : ∀ i < n, Fits B (key i))
    (spec : ∀ i < n, (f i).1 = key i ∧ (f i).2 ≤ c) :
    Sorted n key (sort n B f).1 ∧ (sort n B f).2 ≤ 67+44*B+n*(8*c+119) :=
  accumulate (B := B) (c := c) (key := key) (tabulate n ret)
    (fun a => pass (project (·.2.2.2) f) a B)
    (fun a => pass (project (·.2.2.1) f) a B)
    (fun a => pass (project (·.2.1) f) a B)
    (fun a => pass (project (·.1) f) a B) (start n)
    (fun _ _ h => h.project (·.2.2.2) (fun i hi => (fit i hi).2.2.2) spec)
    (fun _ _ h => h.project (·.2.2.1) (fun i hi => (fit i hi).2.2.1) spec)
    (fun _ _ h => h.project (·.2.1) (fun i hi => (fit i hi).2.1) spec)
    (fun _ _ h => h.project (·.1) (fun i hi => (fit i hi).1) spec)

end GMP.Near.Radix
