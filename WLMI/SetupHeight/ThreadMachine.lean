import WLMI.ProductBits.TraceProducts

/-! # The scalar and structural laws required of a threaded interpreter -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.History WLMI.Height WLMI.Model
open WLMI.Twin (tree Link Instruction)
open WLMI.PivotBits.TraceCheck (plain)
variable {K : Type} [Field K] [DecidableEq K] {k l m n : ℕ}
    {x y : V} {a b c : Twin.Tree}

def ordinary : Instruction → Bool
  | .kzero | .kone | .kadd | .ksub | .kmul | .kinv | .test => false
  | _ => true

structure Machine (K : Type) [Field K] [DecidableEq K] where
  g : Gauge K
  link : Link K K
  safe : ℕ → Twin.Tree → V → Prop
  out : Twin.Tree → V → V
  small : ℕ → V → Prop
  mono : ∀ {k l a x}, safe k a x → k ≤ l → safe l a x
  free : ∀ {k a x}, plain a = true → safe k a x
  seq : ∀ {k a b x}, safe k a x → safe k b (out a x) → safe k (.seq a b) x
  pair : ∀ {k a b x}, safe k a x → safe k b x → safe k (.pair a b) x
  branch : ∀ {k a b c x}, safe k a x → safe k b x → safe k c x → safe k (.branch a b c) x
  table : ∀ {k n a x}, (∀ i : Fin n, safe k a (.prod x (.nat i.val))) → safe k (.table n a) x
  fold_all : ∀ {k n a b x}, safe k a x →
    (∀ i : Fin n, ∀ y, safe k b (.prod x (.prod (.nat i.val) y))) → safe k (.fold n a b) x
  out_seq : ∀ a b x, out (.seq a b) x = out b (out a x)
  out_pair : ∀ a b x, out (.pair a b) x = .prod (out a x) (out b x)
  out_branch : ∀ a b c x, out (.branch a b c) x = if (out a x).flag then out b x else out c x
  out_atom : ∀ {o : Instruction} {x}, ordinary o = true → out (.atom o) x = o.apply x
  repr : ∀ {X Y : Type} {f : X → Y} {t : ℕ} {p : Build K f t} {I : Link X X} {J : Link Y Y},
    Twin.Program link I J p.program p.program → ∀ x, out (tree p.program) (I.repr x) = J.repr (f x)
  zero : ∀ x, out (.atom .kzero) x = link.repr 0
  one : ∀ x, out (.atom .kone) x = link.repr 1
  add : ∀ x y, out (.atom .kadd) (.prod (link.repr x) (link.repr y)) = link.repr (x+y)
  sub : ∀ x y, out (.atom .ksub) (.prod (link.repr x) (link.repr y)) = link.repr (x-y)
  bound : ∀ {P : K → Prop} {k x}, PivotBits.Joint g P k → P x → small k (link.repr x)
  invert : ∀ {k x}, small k x → safe k (.atom .kinv) x
  multiply : ∀ {k x}, small k x.fst ∨ small k x.snd → safe k (.atom .kmul) x

namespace Machine

variable (C : Machine K)

abbrev code (x : K) := C.link.repr (K:=ℚ) x
abbrev matrix (X : Tab K m n) :=
  (Twin.vec (Fin m) (Twin.vec (Fin n) C.link)).repr (K:=ℚ) X

theorem out_copy (x : V) : C.out (.atom .copy) x = x :=
  C.out_atom (o:=.copy) rfl

theorem out_fst (x : V) : C.out (.atom .fst) x = x.fst :=
  C.out_atom (o:=.fst) rfl

theorem out_snd (x : V) : C.out (.atom .snd) x = x.snd :=
  C.out_atom (o:=.snd) rfl

theorem out_read (n : ℕ) (x : V) :
    C.out (.atom (.read n)) x = x.fst.read x.snd.natural :=
  C.out_atom (o:=.read n) rfl

theorem literal {x : K} (hx : ProductBits.Fixed.Literal k x) : C.small k (C.code x) :=
  C.bound (ProductBits.Fixed.pool C.g k) hx

theorem entry {X : Tab K m n} (h : Table C.g (Matrix.of X) k) (i : Fin m) (j : Fin n) :
    C.small k (C.code (X i j)) :=
  C.bound ((PivotBits.joint_cells _).mpr h) ⟨i,j,rfl⟩

theorem cells {X : Tab K m n} (h : Table C.g (Matrix.of X) k) (i : Fin m) (j : Fin n) :
    C.small k (((C.matrix X).read i.val).read j.val) := by
  change C.small k (((Twin.Value.array fun i => .array fun j => C.code (X i j)).read i.val).read j.val)
  simpa only [Twin.Value.read,dite_eq_left i.isLt,dite_eq_left j.isLt] using C.entry h i j

theorem inv (ha : plain a = true) (hx : C.small k (C.out a x)) :
    C.safe k (.seq a (.atom .kinv)) x :=
  C.seq (C.free ha) (C.invert hx)

theorem times (ha : plain a = true) (hb : C.safe k b x) (hx : C.small k (C.out a x)) :
    C.safe k (.seq (.pair a b) (.atom .kmul)) x := by
  apply C.seq (C.pair (C.free ha) hb)
  rw [C.out_pair]
  exact C.multiply (.inl hx)

theorem times_right (ha : C.safe k a x) (hb : C.safe k b x) (hx : C.small k (C.out b x)) :
    C.safe k (.seq (.pair a b) (.atom .kmul)) x := by
  apply C.seq (C.pair ha hb)
  rw [C.out_pair]
  exact C.multiply (.inr hx)

theorem sigma (h : ∀ i : Fin n, C.safe k a (.prod x (.nat i.val))) :
    C.safe k (.fold n (.atom .kzero)
      (.seq (.pair (.seq (.pair (.atom .fst) (.seq (.atom .snd) (.atom .fst))) a)
        (.seq (.atom .snd) (.atom .snd))) (.atom .kadd))) x := by
  apply C.fold_all
  · exact C.free rfl
  intro i y
  apply C.seq
  · apply C.pair
    · apply C.seq
      · exact C.free rfl
      simp only [C.out_pair,C.out_seq,C.out_fst,C.out_snd,Twin.Value.fst,Twin.Value.snd]
      exact h i
    · exact C.free rfl
  · exact C.free rfl

end Machine
end WLMI.ThreadBits
end
