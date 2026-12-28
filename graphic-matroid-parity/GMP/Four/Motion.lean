import GMP.Four.Seal

/-!
# Moving a repair certificate to a later date

A current cut consists of an old cut plus a constant and a sum
of cut functions of intervening blocks. For a surviving row, only
these latter summands require equal incidences on its two heads.
They can be constant on the four terminals or give the stored
split. This treats the two possible locations of the shell bud
by the same parity argument.
-/

namespace GMP.Four

variable {V E U Y C : Type} {x z r s t : E} {u v w : V} {Q : V → Prop}
  {A B D : U} {y j : Y} {p p' : Pattern} {i d k h : ℕ} {c : C} {b : Option C}

namespace Scene

variable {m : Scene V E U Y C}

def add (f g : V → Bool) (v : V) := f v ^^ g v

inductive Sum (S : (V → Bool) → Prop) : (V → Bool) → Prop
  | constant (a : Bool) : Sum S (fun _ => a)
  | basic {f} : S f → Sum S f
  | add {f g} : Sum S f → Sum S g → Sum S (Scene.add f g)

variable {f g : V → Bool} {S : (V → Bool) → Prop} {q : Quad V}

theorem add_parity (q : Quad V) (f g : V → Bool) :
    q.parity (add f g) = (q.parity f ^^ q.parity g) := by
  have swap (a b c d : Bool) : ((a ^^ c) ^^ (b ^^ d)) = ((a ^^ b) ^^ (c ^^ d)) := by
    decide +revert
  unfold Quad.parity add
  rw [swap (f q.a) (f q.b),swap (f q.c) (f q.d)]
  exact swap _ _ _ _

theorem Along.even (h : Along q f) : q.parity f = false := by
  have a : f q.a = f q.b := h false
  have b : f q.c = f q.d := h true
  simp [Quad.parity,a,b]

theorem Along.add (a : Along q f) (b : Along q g) : Along q (Scene.add f g) :=
  fun i => congrArg₂ (fun x y : Bool => x ^^ y) (a i) (b i)

theorem Sum.along (a : Sum S f) (b : ∀ z, S z → Along q z) : Along q f := by
  induction a with
  | constant u => exact fun _ => rfl
  | basic h => exact b _ h
  | add _ _ l r => exact l.add r

theorem Sum.same (a : Sum S f) (b : ∀ z, S z → z u = z v) : f u = f v := by
  induction a with
  | constant u => rfl
  | basic h => exact b _ h
  | add _ _ l r => exact congrArg₂ (fun x y : Bool => x ^^ y) l r

theorem cancel (h : Along (q.perm p) g) (k : ¬ q.Touch (add f g)) : ¬ q.Touch f := by
  have no := mt ((Quad.perm_touch q p (add f g)).mp) k
  rw [← Quad.perm_touch q p]
  unfold Quad.Touch at *
  simpa only [add_parity,h.even,Bool.xor_false] using no

def additive (m : Scene V E U Y C) (y : Y) (d : ℕ) (f : V → Bool) :=
  ∃ A, m.cuts.level A ≤ d ∧ ¬ (m.row y).Touch (m.value A) ∧ f = m.value A

variable {E' U' Y' C' : Type} {m' : Scene V E' U' Y' C'} {y' : Y'}

structure Moves (m : Scene V E U Y C) (y : Y)
    (m' : Scene V E' U' Y' C') (y' : Y') (d : ℕ) : Prop where
  same : m'.row y' = m.row y
  anchor : m'.PairRow y' d
  change : ∀ B, m'.cuts.level B ≤ d →
    ∃ A, m.cuts.level A ≤ m'.cuts.level B ∧ ∃ g, Sum (m.additive y (m'.cuts.level B)) g ∧
      m'.value B = add (m.value A) g

theorem Seal.move (h : m.Seal y d p) (a : m.Moves y m' y' d) : m'.Seal y' d p := by
  refine ⟨a.anchor,?_,?_⟩
  · rw [a.same]
    intro B lt
    obtain ⟨A,l,g,b,eq⟩ := a.change _ lt.le
    rintro ⟨u,hu,v,hv,bad⟩
    have same (D) (hd : m.cuts.level D ≤ m'.cuts.level B) : m.value D u = m.value D v :=
      h.quiet.same hu hv _ (hd.trans_lt lt) (allows _)
    apply bad
    rw [eq,add,add,same A l]
    rw [b.same (u := u) (v := v) (by
      rintro _ ⟨D,e,_,rfl⟩
      exact same _ e)]
  · intro B le ev
    obtain ⟨A,l,g,b,eq⟩ := a.change _ le
    have auxg : Along (m.aux y p) g := b.along (by
      rintro _ ⟨D,e,even,rfl⟩
      exact h.preserved D (e.trans le) even)
    rw [a.same,eq] at ev
    rw [aux,a.same,eq]
    exact (h.preserved A (l.trans le) (cancel auxg ev)).add auxg

end Scene
end GMP.Four
