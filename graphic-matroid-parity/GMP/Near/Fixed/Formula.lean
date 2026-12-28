import GMP.Near.Fixed.Bound

/-!
# Compositional scalar formulas

A formula contains its actual expression and a proof of its value.
The combinators only call operations in the checked language. Their
bounds follow from the syntax certificate, uniformly over the input.
-/

namespace GMP.Near.Fixed

open GMP.Cost GMP.Reduction.ArrayCode

structure Formula (F : Type) [Field F] [DecidableEq F] {X Y : Type} (f : X → Y) where
  run : X → Run Y
  check : Expr F run
  value : ∀ x, (run x).1 = f x

namespace Formula

variable {F X Y Z A : Type} [Field F] [DecidableEq F] {f : X → Y} {g : X → Z}

theorem bounded (p : Formula F f) : ∃ c, ∀ x, (p.run x).2 ≤ c := p.check.bounded

def pure (s : Scalar F Y) (p : View F f) : Formula F f :=
  ⟨fun x => ret (f x),.value s p,fun _ => rfl⟩

def lift {p : X → Run Y} (h : Expr F p) : Formula F (fun x => (p x).1) :=
  ⟨p,h,fun _ => rfl⟩

def focus {h : A → X} (p : View F h) (q : Formula F f) : Formula F (fun a => f (h a)) :=
  ⟨fun a => q.run (h a),.input p q.check,fun _ => q.value _⟩

def save {e : X × Y → Z} (p : Formula F f) (q : Formula F e) :
    Formula F (fun x => e (x,f x)) :=
  ⟨fun x => Cost.bind (p.run x) fun y => q.run (x,y),.bind p.check q.check,by
    intro x
    rw [Cost.bind_val,q.value,p.value]⟩

def comp {h : Y → Z} (p : Formula F f) (q : Formula F h) : Formula F (fun x => h (f x)) :=
  p.save (focus (.snd .arg) q)

def pair (p : Formula F f) (q : Formula F g) : Formula F (fun x => (f x,g x)) :=
  p.save ((focus (.fst .arg) q).save
    (pure (.pair p.check.scalar q.check.scalar) (.pair (.snd (.fst .arg)) (.snd .arg))))

def left {h : X → Y × Z} (s : Scalar F Y) (p : Formula F h) :
    Formula F (fun x => (h x).1) := p.comp (pure s (.fst .arg))

def right {h : X → Y × Z} (s : Scalar F Z) (p : Formula F h) :
    Formula F (fun x => (h x).2) := p.comp (pure s (.snd .arg))

def ite {test : X → Prop} {h : X → Y} (dec : DecidablePred test)
    (t : Formula F (fun x => @decide (test x) (dec x)))
    (yes : Formula F f) (no : Formula F h) :
    Formula F (fun x => @ite Y (test x) (dec x) (f x) (h x)) :=
  ⟨fun x => branch (t.run x) (fun _ => yes.run x) (fun _ => no.run x),
    .branch t.check yes.check no.check,by
      intro x
      simp only [branch,t.value,decide_eq_true_eq]
      split
      · exact yes.value _
      exact no.value _⟩

def length {a : X → Array Y} (p : View F a) : Formula F (fun x => (a x).size) :=
  lift (.size p)

def read {a : X → Array Y} {i : X → ℕ} {d : X → Y} (s : Scalar F Y)
    (p : View F a) (q : Formula F i) (y : View F d) :
    Formula F (fun x => (a x)[i x]?.getD (d x)) :=
  q.save (lift (.read s (.comp (.fst .arg) p) (.snd .arg) (.comp (.fst .arg) y)))

variable {u v : X → ℕ} {b c : X → Bool}

def add (p : Formula F u) (q : Formula F v) : Formula F (fun x => u x + v x) :=
  (p.pair q).comp (lift (.idx .add (.fst .arg) (.snd .arg)))

def sub (p : Formula F u) (q : Formula F v) : Formula F (fun x => u x - v x) :=
  (p.pair q).comp (lift (.idx .sub (.fst .arg) (.snd .arg)))

def mul (p : Formula F u) (q : Formula F v) : Formula F (fun x => u x * v x) :=
  (p.pair q).comp (lift (.idx .mul (.fst .arg) (.snd .arg)))

def div (p : Formula F u) (q : Formula F v) : Formula F (fun x => u x / v x) :=
  (p.pair q).comp (lift (.idx .div (.fst .arg) (.snd .arg)))

def mod (p : Formula F u) (q : Formula F v) : Formula F (fun x => u x % v x) :=
  (p.pair q).comp (lift (.idx .mod (.fst .arg) (.snd .arg)))

def lt (p : Formula F u) (q : Formula F v) : Formula F (fun x => decide (u x < v x)) :=
  (p.pair q).comp (lift (.idx .lt (.fst .arg) (.snd .arg)))

def le (p : Formula F u) (q : Formula F v) : Formula F (fun x => decide (u x ≤ v x)) :=
  (p.pair q).comp (lift (.idx .le (.fst .arg) (.snd .arg)))

def eq (p : Formula F u) (q : Formula F v) : Formula F (fun x => decide (u x = v x)) :=
  (p.pair q).comp (lift (.idx .eq (.fst .arg) (.snd .arg)))

def neg (p : Formula F b) : Formula F (fun x => !b x) :=
  p.comp (lift (.neg .arg))

def and (p : Formula F b) (q : Formula F c) : Formula F (fun x => b x && c x) :=
  (p.pair q).comp (lift (.conj (.fst .arg) (.snd .arg)))

def or (p : Formula F b) (q : Formula F c) : Formula F (fun x => b x || c x) :=
  (p.pair q).comp (lift (.disj (.fst .arg) (.snd .arg)))

def isTrue (p : Formula F b) : Formula F (fun x => decide (b x = true)) :=
  ⟨p.run,p.check, by intro x; simp [p.value]⟩

def toNat (p : Formula F b) : Formula F (fun x => (b x).toNat) :=
  ⟨fun x => branch (p.run x) (fun _ => ret 1) (fun _ => ret 0),
    .branch p.check (.value .index (.lit .index 1)) (.value .index (.lit .index 0)),by
      intro x
      cases h : b x <;> simp [branch,p.value,h,ret]⟩

end Formula
end GMP.Near.Fixed
