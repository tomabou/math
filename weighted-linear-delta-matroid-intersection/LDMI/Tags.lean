import LDMI.Memory

/-! Branches by an optional value, a side tag or a search region. -/
namespace LDMI
variable {K W Γ V A B C : Type} [Field K] [DecidableEq K] [Field W] [LinearOrder W]
  {m : Scale K W} {a b d i j k : ℕ}

namespace Prog
def splitOpt {t : Γ → Option A} {f : Γ → B} {g : Γ × A → B}
    (c : Prog m a i t) (p : Prog m b j f) (q : Prog m d k g) :
    Prog m (max a (max b d)) (i+j+k+3)
      (fun x => match t x with | none => f x | some y => g (x,y)) :=
  (c.casesOpt p q).congr fun x => by cases t x <;> rfl

def splitSum {t : Γ → A ⊕ B} {f : Γ × A → C} {g : Γ × B → C}
    (c : Prog m a i t) (p : Prog m b j f) (q : Prog m d k g) :
    Prog m (max a (max b d)) (i+j+k+3)
      (fun x => match t x with | .inl y => f (x,y) | .inr z => g (x,z)) :=
  (c.casesSum p q).congr fun x => by cases t x <;> rfl

def splitSite {t : Γ → Site V} {f : Γ → B} {g : Γ × V → B}
    (c : Prog m a i t) (p : Prog m b j f) (q : Prog m d k g) :
    Prog m (max a (max b d)) (i+5+j+k+3)
      (fun x => match t x with | .all => f x | .inner y => g (x,y)) :=
  ((c.unpack .site).casesOpt p q).congr fun x => by cases t x <;> rfl

def allSite (m : Scale K W) (Γ V : Type) : Prog m 0 8 (fun _ : Γ => (Site.all : Site V)) :=
  (no m Γ V).pack .site
def inner {t : Γ → V} (p : Prog m a i t) :
    Prog m a (i+10) (fun x => Site.inner (t x)) := p.yes.pack .site

def isInner [DecidableEq V] {t : Γ → Site V} {f : Γ → V}
    (c : Prog m a i t) (v : Range m V) (p : Prog m b j f) :
    Test m (max a b) (i+j+40) (fun x => t x = .inner (f x)) := by
  let q := c.splitSite (lit m Γ false) ((last m Γ V).eqI v (p.up V)).flag
  refine ⟨_,q.fit _ _ (by omega) (by omega),?_⟩
  intro x
  cases t x <;> simp
end Prog

namespace Test
variable [DecidableEq V]

def filter {s : Γ × V → Prop} (p : Test m a i s) [DecidablePred s]
    (v : Range m V) {S : Γ → Finset V} (q : Prog m b j S) (ha : max a b < 3 := by decide) :
    Prog m (max a b + 1) (i+j+40)
      (fun x => (S x).filter (fun l => s (x,l))) := by
  let u := ((Prog.last m Γ V).mem v (q.up V)).and p
  exact (u.mask v (S := fun x => (S x).filter (fun l => s (x,l)))
    (fun _ _ => by simp only [Finset.mem_filter]) (by omega)).fit _ _ (by omega) (by omega)

end Test
end LDMI
