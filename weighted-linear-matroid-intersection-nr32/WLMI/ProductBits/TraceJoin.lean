import WLMI.ProductBits.TraceMaps

/-!
# Executing the actual recursive subproduct on both encoded handles

The decoded value need not be known for the charge estimate of the
decoder. Each recursive call receives the two mathematical linear blocks.
-/
noncomputable section
namespace WLMI.ProductBits.Ordinary
open WLMI.Twin (tree Value)
open WLMI.History WLMI.Model WLMI.BodyHeight
open WLMI.PivotBits.TraceCheck
variable {k m n a b c d q t : ℕ} {x y z : V} {A B : Twin.Tree}

def handle (X : Tab ℚ m n) := (tableOf m n).repr (K:=ℚ) X

def inputs (X : Tab ℚ m k) (Y : Tab ℚ k n) : V := .prod (handle X) (handle Y)

def Charged (q : ℕ) (p : MM.Product ℚ m n k t) (X : Tab ℚ m k) (Y : Tab ℚ k n) :=
  OK q (tree p.program) (inputs X Y)

structure Feeds (q : ℕ) (a : Twin.Tree) (x y : V) : Prop where
  safe : OK q a x
  eq : out a x = y

theorem Feeds.plain (h : PivotBits.TraceCheck.plain A = true) (hv : out A x = y) :
    Feeds q A x y := ⟨free h,hv⟩

theorem Feeds.pair (ha : Feeds q A x y) (hb : Feeds q B x z) :
    Feeds q (.pair A B) x (.prod y z) :=
  ⟨PivotBits.TraceCheck.pair ha.safe hb.safe,
    (out_pair A B x).trans (congrArg₂ Value.prod ha.eq hb.eq)⟩

theorem Feeds.use (y : V) (ha : Feeds q A x y) (hb : OK q B y) :
    OK q (.seq A B) x := by
  apply seq ha.safe
  rw [ha.eq]
  exact hb

theorem Feeds.seq (y : V) (ha : Feeds q A x y) (hb : Feeds q B y z) :
    Feeds q (.seq A B) x z := by
  refine ⟨Feeds.use y ha hb.safe,?_⟩
  rw [out_seq,ha.eq,hb.eq]

theorem encoding (P : MM.Coeff a b d) (hp : Fixed.weight P ≤ q)
    (X : Tab ℚ (a*m) (b*n)) (i : Fin d) :
    Feeds q (tree (MM.encode (K:=ℚ) (m:=m) (n:=n) P).program) (.prod (handle X) (.nat i.val))
      (handle (MM.linearBlock P X i)) :=
  ⟨(encode P m n _).mono hp,
    PivotBits.TraceCheck.repr (p:=MM.encode (m:=m) (n:=n) P)
      (Twin.Proofs.WLMI.MM.encode (Twin.base (@Eq ℚ)) P) (X,i)⟩

theorem resizing (a b : ℕ) (X : Tab ℚ m n) :
    Feeds q (tree (MM.resizeCode (K:=ℚ) (m:=m) (n:=n) a b).program)
      (handle X) (handle (MM.resize a b X)) :=
  ⟨free rfl,
    PivotBits.TraceCheck.repr (p:=MM.resizeCode a b)
      (Twin.Proofs.WLMI.MM.resizeCode (Twin.base (@Eq ℚ)) a b) X⟩

theorem join (F : MM.Formula a b c d) (p : MM.Product ℚ m n k t)
    (X : Tab ℚ (a*m) (c*k)) (Y : Tab ℚ (c*k) (b*n))
    (hq : Fixed.size F ≤ q)
    (hp : ∀ i, Charged q p (MM.linearBlock F.P X i) (MM.linearBlock F.Q Y i)) :
    Charged q (MM.joinProduct F p) X Y := by
  unfold Charged
  apply seq
  · apply table
    intro i
    apply Feeds.use (inputs (MM.linearBlock F.P X i) (MM.linearBlock F.Q Y i))
    · unfold inputs
      apply Feeds.pair
      · apply Feeds.seq (.prod (handle X) (.nat i.val))
        · apply Feeds.plain
          · rfl
          · simplifyOut
        · exact encoding F.P ((Fixed.encL F).trans hq) X i
      · apply Feeds.seq (.prod (handle Y) (.nat i.val))
        · apply Feeds.plain
          · rfl
          · simplifyOut
        · exact encoding F.Q ((Fixed.encR F).trans hq) Y i
    · exact hp i
  · exact (decode F.R m n _).mono ((Fixed.dec F).trans hq)

theorem pad (hm : m ≤ a) (hn : n ≤ b) (hk : k ≤ c) (p : MM.Product ℚ a b c t)
    (X : Tab ℚ m k) (Y : Tab ℚ k n)
    (hp : Charged q p (MM.resize a c X) (MM.resize c b Y)) :
    Charged q (MM.padProduct hm hn hk p) X Y := by
  unfold Charged
  apply seq
  · apply Feeds.use (inputs (MM.resize a c X) (MM.resize c b Y))
    · unfold inputs
      apply Feeds.pair
      · apply Feeds.seq (handle X)
        · exact Feeds.plain rfl rfl
        · exact resizing a c X
      · apply Feeds.seq (handle Y)
        · exact Feeds.plain rfl rfl
        · exact resizing c b Y
    · exact hp
  · exact free rfl

end WLMI.ProductBits.Ordinary
