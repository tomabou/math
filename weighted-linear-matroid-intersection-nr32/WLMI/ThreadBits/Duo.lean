import WLMI.ThreadBits.Stock

/-! # A rectangular low-rank inverse on arbitrary input, including a singular core -/
noncomputable section
namespace WLMI.ThreadBits.Woodbury
open WLMI.History WLMI.Height WLMI.Gauss Matrix
open WLMI.Twin (tree)
variable {K : Type} [Field K] [DecidableEq K]
variable {n r t b k a d s c : ℕ} {C : Machine K} {F : MM.Family a a a (a+a+d)}

def coreBits (C : Machine K) (n b c : ℕ) := c+b+C.g.loss+n+1
def resultBits (C : Machine K) (n r b c : ℕ) :=
  b+r*(coreBits C n b c+C.g.loss+r)+C.g.loss+r

def fee (C : Machine K) (F : MM.Family a a a (a+a+d)) (s n b c : ℕ) :=
  max (Product.fee C F.rule s b) (Inverse.price C F s (coreBits C n b c))

theorem identityPlus {A : Sq K r} (ha : Table C.g A b) : Table C.g (1+A) (b+1) := by
  obtain ⟨p,hp,hp',ep⟩ := ha
  refine ⟨p,hp,C.g.mono (Nat.le_succ _) hp',?_⟩
  intro i j
  rw [Matrix.add_apply,mul_add]
  apply C.g.plus _ (ep i j)
  rw [Matrix.one_apply]
  split
  · rwa [mul_one]
  · rw [mul_zero]
    exact C.g.zero _

theorem core {X : Mat K n r} {Y : Mat K r n} (hx : Table C.g X b) (hy : Table C.g Y c) :
    Table C.g (1+Y*X) (coreBits C n b c) := by
  have h := identityPlus (hy.times hx)
  rw [Fintype.card_fin] at h
  exact h

theorem result {X : Mat K n r} {Y : Mat K r n} (hx : Table C.g X b) (hy : Table C.g Y c) :
    Table C.g (X*(1+Y*X)⁻¹) (resultBits C n r b c) := by
  have h := hx.times (core hx hy).inverseAll
  rw [Fintype.card_fin] at h
  exact h

theorem eye (C : Machine K) (X : Mat K n r) (Y : Mat K r n) :
    Runs C k (tree (Gauss.eyeCode (K:=K) (X:=Mat K n r × Mat K r n) (m:=r)).program)
      (.prod (C.matrix X) (C.matrix Y)) (C.matrix (1 : Sq K r)) :=
  ⟨C.free rfl,C.repr (p:=Gauss.eyeCode) (Twin.Proofs.WLMI.Gauss.eyeCode C.link
    (Twin.pair (Inverse.matLink C n r) (Inverse.matLink C r n))) (X,Y)⟩

theorem duo {P : MM.Product K n r r t} {Q : MM.Product K r r n t}
    {J : Model.Build K (fun A : Sq K r => A⁻¹) t}
    (h : Stock C F s P Q J) {X : Mat K n r} {Y : Mat K r n}
    (hx : Table C.g X b) (hy : Table C.g Y c) :
    C.safe (fee C F s n b c) (tree (Wood.duoCode P Q J).program)
      (.prod (C.matrix X) (C.matrix Y)) := by
  let k := fee C F s n b c
  have hk : Product.fee C F.rule s b ≤ k := le_max_left ..
  have hj : Inverse.price C F s (coreBits C n b c) ≤ k := le_max_right ..
  have p := Inverse.left C (k:=k) (C.matrix X) (C.matrix Y)
  have q := Inverse.right C (k:=k) (C.matrix X) (C.matrix Y)
  have hp := (q.pair p).seq ((h.inner Y X hx).mono hk)
  have hu := ((eye C X Y).pair hp).seq (Inverse.add C _ _)
  have hv := hu.seq ((h.invert _ (core hx hy)).mono hj)
  exact Runs.use _ (p.pair hv) (C.mono (h.front X _ hx) hk)

end WLMI.ThreadBits.Woodbury
