import WLMI.ThreadBits.Control

/-! # The actual child calls and all six products of an update -/
noncomputable section
namespace WLMI.ThreadBits.Inverse
open Height PivotBits Gauss Twin
variable {K : Type} [Field K] [DecidableEq K] {C : Machine K}
variable {r m k s u a t L : ℕ} {Y : Sq K r} {A B : Sq K (m+m)}
  {E : Engine K m a}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem update_run {P : MM.Product K (m+m) (m+m) (m+m) t} (hp : Products C P s u k)
    (he : Certified C E s u k) (hm : m+m ≤ s)
    (hs : r ≤ s) (hy : Table C.g Y u)
    (ha : PivotBits.Local Y A) (hb : Sequential A B) (i j : Bool) :
    Runs C k (tree (updateCode P E i j).program) (.prod (C.matrix A) (C.matrix B))
      (.prod (C.matrix A) (C.matrix (Gauss.update E.inv i j A B))) := by
  have hA := local_height hs hy ha
  have hB := partial_height hs hy ha hm hb
  have hC := partial_height hs hy (ha.update hb) hm
    (Sequential.quad (s:=i) (t:=j) (he.sweeps _))
  have hL := complement (product_height hB hA)
  have hR := complement (product_height hA hB)
  have hc : width C s u ≤ cap C s u := by unfold cap; omega
  have hd : width C s u+width C s u+C.g.loss+(m+m)+1 ≤ cap C s u := by unfold cap; omega
  have h₁ := hp.run hB hA hc hc
  have h₂ := hp.run hA hB hc hc
  have h₃ := hp.run hL hC hd hc
  have h₄ := hp.run (product_height hL hC) hR (by unfold cap; omega) hd
  have f := left C (k:=k) (C.matrix A) (C.matrix B)
  have g := right C (k:=k) (C.matrix A) (C.matrix B)
  have one := eye C (k:=k) A B
  have h₅ := ((one.pair ((g.pair f).seq h₁)).seq (sub C _ _))
  have h₆ := ((one.pair ((f.pair g).seq h₂)).seq (sub C _ _))
  have child := he.runs hs hy ((ha.update hb).part i j)
  have plug := (((residual hp hm hA hB).seq (crop C _ i j)).seq child).seq (paste C _ j i)
  have post := ((((h₅.pair plug).seq h₃).pair h₆).seq h₄)
  exact f.pair ((g.pair post).seq (add C _ _))

theorem doubled {P : MM.Product K (m+m) (m+m) (m+m) (L*(m+m)*(m+m))}
    (hp : Products C P s u k) (he : Certified C E s u k)
    (hm : m+m ≤ s) (hm' : 0 < m) :
    Certified C (Gauss.double (L:=L) P E hm') s u k := by
  refine ⟨Sequential.four he.sweeps,?_⟩
  intro r Y A hs hy ha
  have start : Runs C k (tree (zeroCode (K:=K) (X:=Sq K (m+m)) (m:=m+m) (n:=m+m)).program)
      (C.matrix A) (C.matrix (0 : Sq K (m+m))) :=
    zero C A
  have b₀ : Sequential A 0 := Sequential.zero A
  have b₁ : Sequential A (Gauss.update E.inv false false A 0) := b₀.next he.sweeps false false
  have b₂ : Sequential A (Gauss.update E.inv true false A _) := b₁.next he.sweeps true false
  have b₃ : Sequential A (Gauss.update E.inv false true A _) := b₂.next he.sweeps false true
  have q₀ := (copy C _).pair start
  have q₁ := q₀.seq (update_run hp he hm hs hy ha b₀ false false)
  have q₂ := q₁.seq (update_run hp he hm hs hy ha b₁ true false)
  have q₃ := q₂.seq (update_run hp he hm hs hy ha b₂ false true)
  have q₄ := q₃.seq (update_run hp he hm hs hy ha b₃ true true)
  exact q₄.seq (right C _ _)

theorem loosen {E : Engine K m a} (h : Certified C E s u k) (he : a ≤ t) :
    Certified C (E.loosen he) s u k :=
  ⟨h.sweeps,fun hs hy ha => h.runs hs hy ha⟩

theorem change_side {n : ℕ} (hd : m=n) (hc : a=t)
    {e : Engine K m a = Engine K n t} (h : Certified C E s u k) :
    Certified C (e.mp E) s u k := by
  subst n t; exact h

def Supports (C : Machine K) (P : Scheme K s L) (u k : ℕ) : Prop :=
  ∀ j (hj : 0 < j) (hs : j ≤ s), Products C (P.products j hj hs) s u k

theorem powered {P : Scheme K s L} (hp : Supports C P u k)
    (hk : width C s u ≤ k) (j : ℕ) (hs : 2^j ≤ s) :
    Certified C (Gauss.power P j hs) s u k := by
  induction j with
  | zero => exact loosen (certified_small hk) _
  | succ j ih =>
    have h₀ : 2^j ≤ s := by rw [pow_succ] at hs; omega
    let f := fun z => level L*(j+1+1)*z*z
    have h₁ := pow_succ 2 j
    have h₂ := mul_two (2^j : ℕ)
    apply change_side h₁.symm (congrArg f h₁).symm
    apply change_side h₂.symm (congrArg f h₂).symm
    exact loosen (doubled (L:=L) (hp _ _ _) (ih h₀) (by omega) (by positivity)) _
    · rw [h₁,h₂]

end WLMI.ThreadBits.Inverse
end
