import GMP.Near.Micro.Poly

/-!
# Composing checked scalar algorithms for one table entry
-/

namespace GMP.Near.Micro

open GMP.Cost GMP.Near.Fixed GMP.Reduction.ArrayCode GMP.Queries.Digit

structure Code {X Y : Type} (w : X → ℕ) (f : X → Y) where
  run : X → Run Y
  checked : Checked Bit (fun x => keep x (run x))
  value : ∀ x, (run x).1 = f x
  time : Poly w (fun x => (run x).2)

namespace Code

variable {W X Y Z : Type} {w v : X → ℕ} {u : W → ℕ}
    {f : X → Y} {g : X × Y → Z} {proj : W → X}

def fixed (w : X → ℕ) (p : Formula Bit f) : Code w f where
  run x := Cost.bind (p.run x) ret
  checked := .bind p.check (.value .arg)
  value x := p.value x
  time := by
    obtain ⟨k,b⟩ := p.bounded
    refine (Poly.const w (k+1)).mono ?_
    intro x
    simp only [Cost.bind,ret]; have := b x; omega

def reindex (p : Code w f) (sub : Formula Bit proj) (le : ∀ y, w (proj y) ≤ u y) :
    Code u (fun y => f (proj y)) where
  run y := Cost.bind (sub.run y) p.run
  checked := .bind sub.check (.output (.frame p.checked) (.split .arg .snd))
  value y := by rw [Cost.bind_val,p.value,sub.value]
  time := by
    obtain ⟨k,b⟩ := sub.bounded
    refine (((Poly.const u k).add (p.time.change proj le)).plus 1).mono ?_
    intro y
    rw [Cost.bind_cost,sub.value]
    exact Nat.add_le_add_right (Nat.add_le_add_right (b y) _) _

def weaken (p : Code w f) (le : ∀ x, w x ≤ v x) : Code v f :=
  ⟨p.run,p.checked,p.value,p.time.weaken le⟩

def cast {q : X → Y} (p : Code w f) (eq : ∀ x, f x = q x) : Code w q :=
  ⟨p.run,p.checked,fun x => (p.value x).trans (eq x),p.time⟩

def bind (p : Code w f) (q : Code (fun z : X × Y => w z.1) g) :
    Code w (fun x => g (x,f x)) where
  run := Fixed.pass p.run q.run
  checked := checkedPass p.checked q.checked
  value x := by simp only [Fixed.pass,Cost.bind,p.value,q.value]
  time := (p.time.add (q.time.change (fun x => (x,(p.run x).1)) (fun _ => le_rfl))).plus 1

def after (p : Code w f) (q : Formula Bit g) : Code w (fun x => g (x,f x)) :=
  p.bind (Code.fixed _ q)

def both {k : X → Z} (p : Code w f) (q : Code w k) : Code w (fun x => (f x,k x)) where
  run := Fixed.both p.run q.run
  checked := checkedBoth p.checked q.checked
  value x := by simp only [Fixed.both,Cost.bind,p.value,q.value,ret]
  time := (p.time.add (q.time.plus 1)).plus 1

end Code

end GMP.Near.Micro
