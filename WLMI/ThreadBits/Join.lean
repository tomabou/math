import WLMI.ThreadBits.Maps

/-! # Threaded output handles, products and zero padding -/
noncomputable section
namespace WLMI.ThreadBits
open WLMI.Twin (tree Value)
open WLMI.History WLMI.Model WLMI.ProductBits
open WLMI.PivotBits.TraceCheck (plain)
variable {K : Type} [Field K] [DecidableEq K]
variable {k m n a b c d q t : ℕ} {x y z : V} {A B : Twin.Tree}

structure Runs (C : Machine K) (q : ℕ) (a : Twin.Tree) (x y : V) : Prop where
  check : C.safe q a x
  value : C.out a x = y

variable {C : Machine K}

theorem Runs.plain (h : plain A = true) (hv : C.out A x = y) :
    Runs C q A x y := ⟨C.free h,hv⟩

theorem Runs.pair (ha : Runs C q A x y) (hb : Runs C q B x z) :
    Runs C q (.pair A B) x (.prod y z) :=
  ⟨C.pair ha.check hb.check,(C.out_pair A B x).trans (congrArg₂ Value.prod ha.value hb.value)⟩

theorem Runs.use (y : V) (ha : Runs C q A x y) (hb : C.safe q B y) :
    C.safe q (.seq A B) x := by
  apply C.seq ha.check
  rw [ha.value]
  exact hb

theorem Runs.seq (ha : Runs C q A x y) (hb : Runs C q B y z) :
    Runs C q (.seq A B) x z := by
  refine ⟨Runs.use y ha hb.check,?_⟩
  rw [C.out_seq,ha.value,hb.value]

namespace Product
variable (C)

theorem encoding (P : MM.Coeff a b d) (hp : Fixed.weight P ≤ q)
    (X : Tab K (a*m) (b*n)) (i : Fin d) :
    Runs C q (tree (MM.encode (K:=K) (m:=m) (n:=n) P).program) (.prod (C.matrix X) (.nat i.val))
      (C.matrix (MM.linearBlock P X i)) :=
  ⟨C.mono (encode C P m n _) hp,
    C.repr (p:=MM.encode (m:=m) (n:=n) P)
      (Twin.Proofs.WLMI.MM.encode C.link P) (X,i)⟩

theorem resizing (a b : ℕ) (X : Tab K m n) :
    Runs C q (tree (MM.resizeCode (K:=K) (m:=m) (n:=n) a b).program)
      (C.matrix X) (C.matrix (MM.resize a b X)) :=
  ⟨C.free rfl,
    C.repr (p:=MM.resizeCode a b)
      (Twin.Proofs.WLMI.MM.resizeCode C.link a b) X⟩

theorem join (F : MM.Formula a b c d) (p : MM.Product K m n k t)
    (X : Tab K (a*m) (c*k)) (Y : Tab K (c*k) (b*n))
    (hq : Fixed.size F ≤ q)
    (hp : ∀ i, Charged C q p (MM.linearBlock F.P X i) (MM.linearBlock F.Q Y i)) :
    Charged C q (MM.joinProduct F p) X Y := by
  unfold Charged
  apply C.seq
  · apply C.table
    intro i
    apply Runs.use (inputs C (MM.linearBlock F.P X i) (MM.linearBlock F.Q Y i))
    · unfold inputs
      apply Runs.pair
      · apply Runs.seq (y:=.prod (C.matrix X) (.nat i.val))
        · apply Runs.plain
          · rfl
          · threadOut C
        · exact encoding C F.P ((Fixed.encL F).trans hq) X i
      · apply Runs.seq (y:=.prod (C.matrix Y) (.nat i.val))
        · apply Runs.plain
          · rfl
          · threadOut C
        · exact encoding C F.Q ((Fixed.encR F).trans hq) Y i
    · exact hp i
  · exact C.mono (decode C F.R m n _) ((Fixed.dec F).trans hq)

theorem pad (hm : m ≤ a) (hn : n ≤ b) (hk : k ≤ c) (p : MM.Product K a b c t)
    (X : Tab K m k) (Y : Tab K k n)
    (hp : Charged C q p (MM.resize a c X) (MM.resize c b Y)) :
    Charged C q (MM.padProduct hm hn hk p) X Y := by
  unfold Charged
  apply C.seq
  · apply Runs.use (inputs C (MM.resize a c X) (MM.resize c b Y))
    · unfold inputs
      apply Runs.pair
      · apply Runs.seq (y:=C.matrix X)
        · apply Runs.plain; rfl; threadOut C
        · exact resizing C a c X
      · apply Runs.seq (y:=C.matrix Y)
        · apply Runs.plain; rfl; threadOut C
        · exact resizing C c b Y
    · exact hp
  · exact C.free rfl

end Product
end WLMI.ThreadBits
