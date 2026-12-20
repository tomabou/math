import LDMI.Compose

/-! Scalar control, individual array reads and formation of records.
A predicate in a program is accompanied by a program computing its bit.
No arbitrary proposition can be evaluated by a branch instruction. -/
namespace LDMI
variable {K W Γ A B C I : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b d i j k : ℕ}

structure Test (m : Scale K W) (d c : ℕ) (p : Γ → Prop) where
  bit : Γ → Bool
  prog : Prog m d c bit
  spec : ∀ x, bit x = true ↔ p x

namespace Prog
variable {f : Γ → A} {g : Γ → B}

def last (m : Scale K W) (Γ I : Type) : Prog m 0 3 (fun x : Γ × I => x.2) := prim m .pairR
def ctx (m : Scale K W) (Γ I : Type) : Prog m 0 3 (fun x : Γ × I => x.1) := prim m .pairL

def pack (p : Prog m a i f) (t : Tag A B) :
    Prog m a (i+5) (fun x => t.pack (f x)) := p.act (.pack t)
def unpack (p : Prog m a i g) (t : Tag A B) :
    Prog m a (i+5) (fun x => t.unpack (g x)) := p.act (.unpack t)
def get {f : Γ → I → A} {z : Γ → I} (p : Prog m a i f) (v : Range m I) (q : Prog m b j z) :
    Prog m (max a b) (i+j+2+5) (fun x => f x (z x)) :=
  (p.pair q).act (.read v.axis)
def cell {f : Γ → I → I → A} {z y : Γ → I} (p : Prog m a i f) (v : Range m I)
    (q : Prog m b j z) (r : Prog m d k y) :
    Prog m (max (max a b) d) (i+j+2+5+k+2+5) (fun x => f x (z x) (y x)) :=
  (p.get v q).get v r

def left (p : Prog m a i f) (B : Type) :
    Prog m a (i+5) (fun x => (Sum.inl (f x) : A ⊕ B)) := p.act .left
def right (p : Prog m a i f) (B : Type) :
    Prog m a (i+5) (fun x => (Sum.inr (f x) : B ⊕ A)) := p.act .right
def no (m : Scale K W) (Γ A : Type) : Prog m 0 3 (fun _ : Γ => (none : Option A)) := prim m .no
def yes (p : Prog m a i f) : Prog m a (i+5) (fun x => some (f x)) := p.act .yes
def lit (m : Scale K W) (Γ : Type) (v : Bool) : Prog m 0 3 (fun _ : Γ => v) := prim m (.lit v)

def test {t : Γ → Bool} (p : Prog m a i t) : Test m a i (fun x => t x = true) :=
  ⟨_,p,fun _ => Iff.rfl⟩

def fromDec {s : Γ → Prop} [DecidablePred s] (p : Prog m a i (fun x => decide (s x))) :
    Test m a i s := ⟨_,p,fun _ => decide_eq_true_iff⟩

def eqI [DecidableEq I] {z y : Γ → I} (p : Prog m a i z) (v : Range m I) (q : Prog m b j y) :
    Test m (max a b) (i+j+2+5) (fun x => z x = y x) :=
  fromDec ((p.pair q).act (.eqIdx v.axis))

def mem [DecidableEq I] {z : Γ → I} {S : Γ → Finset I}
    (p : Prog m a i z) (v : Range m I) (q : Prog m b j S) :
    Test m (max b a) (j+i+2+5) (fun x => z x ∈ S x) :=
  fromDec ((q.pair p).act (.member v.axis))

end Prog

namespace Test
variable {s t : Γ → Prop}
def congr (p : Test m a i s) {t : Γ → Prop} (e : ∀ x, s x ↔ t x) :
    Test m a i t := ⟨_,p.prog,fun x => (p.spec x).trans (e x)⟩

def fit (p : Test m a i s) (D C : ℕ) (hd : a ≤ D := by decide) (hc : i ≤ C := by decide) :
    Test m D C s := ⟨_,p.prog.fit D C hd hc,p.spec⟩

def flag (p : Test m a i s) [DecidablePred s] :
    Prog m a i (fun x => decide (s x)) :=
  p.prog.congr (fun x => Bool.eq_iff_iff.mpr ((p.spec x).trans decide_eq_true_iff.symm))

def ite (p : Test m a i s) [DecidablePred s] {f g : Γ → A} (q : Prog m b j f) (r : Prog m d k g) :
    Prog m (max a (max b d)) (i+j+k+3) (fun x => if s x then f x else g x) :=
  (p.prog.cond q r).congr (fun x => if_congr (p.spec x) rfl rfl)

def neg (p : Test m a i s) : Test m (max a (max 0 0)) (i+3+3+3) (fun x => ¬s x) :=
  ⟨_,p.prog.cond (Prog.lit m Γ false) (Prog.lit m Γ true),by intro x; simp [← p.spec]⟩

def and (p : Test m a i s) (q : Test m b j t) :
    Test m (max a (max b 0)) (i+j+3+3) (fun x => s x ∧ t x) :=
  ⟨_,p.prog.cond q.prog (Prog.lit m Γ false),by intro x; simp [← p.spec,← q.spec]⟩

def or (p : Test m a i s) (q : Test m b j t) :
    Test m (max a (max 0 b)) (i+3+j+3) (fun x => s x ∨ t x) :=
  ⟨_,p.prog.cond (Prog.lit m Γ true) q.prog,by intro x; simp [← p.spec,← q.spec]⟩

def imp (p : Test m a i s) (q : Test m b j t) :
    Test m (max a (max b 0)) (i+j+3+3) (fun x => s x → t x) :=
  ⟨_,p.prog.cond q.prog (Prog.lit m Γ true),by intro x; simp [← p.spec,← q.spec,imp_iff_not_or]⟩

def iff (p : Test m a i s) (q : Test m b j t) :
    Test m (max a b) (i+2*j+12) (fun x => s x ↔ t x) :=
  ⟨_,(p.prog.cond q.prog q.neg.prog).fit _ _ (by omega) (by omega),by
    intro x
    have h := q.neg.spec x
    by_cases u : p.bit x = true
    · simp [u,(p.spec x).mp u,q.spec]
    simp [u,mt (p.spec x).mpr u,h]⟩

end Test
end LDMI
