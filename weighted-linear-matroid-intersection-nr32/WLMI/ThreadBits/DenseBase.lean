import WLMI.ThreadBits.Start

/-! # Traces for the two kinds of columns of a dense representation -/
noncomputable section
namespace WLMI.ThreadBits.Dense
open WLMI.History WLMI.Height WLMI.Gauss WLMI.Flag
open WLMI.Twin (tree vec same)
variable {K : Type} [Field K] [DecidableEq K] (C : Machine K)
variable {n m b j t k : ℕ}

abbrev family (n : ℕ) := vec (Fin n) (vec (Color (Fin n)) C.link)
abbrev colors (n : ℕ) := vec (Fin n) (same (A:=Bool))
abbrev axes (n m : ℕ) := Twin.pair (family C (n+m)) (Twin.pair (colors n) (vec (Fin m) C.link))

def mix (b j : ℕ) := b+j+C.g.loss+1
def charge (price : ℕ → ℕ) (b j : ℕ) := max j (price (mix C b j))

structure Ready (T : Glass K n t) (price : ℕ → ℕ) : Prop where
  run : ∀ {b} (M : Sq K n) (A : Family K n), Table C.g M b → Table C.g A b →
    Runs C (price b) (tree T.program) (.prod (C.matrix M) ((family C n).repr A))
      ((family C n).repr (Flag.normalize (M,A)))

theorem atLetter {x : Fin m → K} (hx : Letters C.g x j) (i : Fin m) :
    C.small j ((Start.field C x).read i.val) := by
  have ht : PivotBits.Joint C.g (Set.range x) j := by
    obtain ⟨d,hd,hb,hm⟩ := hx
    refine ⟨d,hd,hb,?_⟩
    rintro _ ⟨q,rfl⟩
    exact hm q
  change C.small j ((Twin.Value.array fun i => C.code (x i)).read i.val)
  rw [Twin.Value.read,dite_eq_left i.isLt]
  exact C.bound ht ⟨i,rfl⟩

theorem form (A : Family K (n+m)) (a : Colors n) (x : Flag.Vec K m) (hx : Letters C.g x j) :
    Runs C j (tree (Flag.formCode (K:=K) (n:=n) (m:=m)).program)
      ((axes C n m).repr (A,a,x)) (C.matrix (Flag.form A a x)) := by
  refine ⟨?_,C.repr (p:=Flag.formCode) (Twin.Proofs.WLMI.Flag.formCode C.link) (A,a,x)⟩
  apply C.table; intro i
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    · apply C.table; intro p
      apply C.seq
      · apply C.pair
        · exact C.free rfl
        · apply C.times
          · rfl
          · exact C.free rfl
          · threadOut C
            exact atLetter C hx p
      · exact C.free rfl
  · exact C.free rfl

theorem gross (A : Family K n) (x : Flag.Vec K n) (hx : Letters C.g x j) :
    Runs C j (tree (Flag.grossCode (K:=K) (n:=n)).program)
      (.prod ((family C n).repr A) (Start.field C x)) (C.matrix (Flag.gross A x)) := by
  refine ⟨?_,C.repr (p:=Flag.grossCode) (Twin.Proofs.WLMI.Flag.grossCode C.link) (A,x)⟩
  apply C.table; intro i
  apply C.table; intro p
  apply C.seq
  · apply C.pair
    · exact C.free rfl
    · apply C.times
      · rfl
      · exact C.free rfl
      · threadOut C
        exact atLetter C hx p
  · exact C.free rfl

theorem complete (A : Family K (n+m)) (a : Colors n) (x : Flag.Vec K m) (hx : Letters C.g x j) :
    C.safe j (tree (Height.Local.completeCode (K:=K) (n:=n) (m:=m)).program)
      ((axes C n m).repr (A,a,x)) :=
  C.seq (C.seq (C.pair (form C A a x hx).check (C.free rfl)) (C.free rfl)) (C.free rfl)

end WLMI.ThreadBits.Dense
