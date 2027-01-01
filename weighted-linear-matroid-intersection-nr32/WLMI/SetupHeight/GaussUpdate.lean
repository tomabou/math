import WLMI.SetupHeight.GaussControl
import WLMI.SetupHeight.TallSteps

/-! # The actual child calls and all six products of an update -/
noncomputable section
namespace WLMI.GaussBits
open Height PivotBits WLMI.TallBits Gauss Twin
variable {r m k s u a t L : ℕ} {Y : Sq ℚ r} {A B : Sq ℚ (m+m)}
  {E : Engine ℚ m a}

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

theorem update_run {P : MM.Product ℚ (m+m) (m+m) (m+m) t} (hp : Products P s u k)
    (he : Certified E s u k) (hm : m+m ≤ s)
    (hs : r ≤ s) (hy : Table rational Y u)
    (ha : PivotBits.Local Y A) (hb : Sequential A B) (i j : Bool) :
    Runs k (tree (updateCode P E i j).program) (.prod (encoded A) (encoded B))
      (.prod (encoded A) (encoded (Gauss.update E.inv i j A B))) := by
  have hA := local_height hs hy ha
  have hB := partial_height hs hy ha hm hb
  have hC := partial_height hs hy (ha.update hb) hm
    (Sequential.quad (s:=i) (t:=j) (he.sweeps _))
  have hL := complement (product_height hB hA)
  have hR := complement (product_height hA hB)
  have hc : width s u ≤ cap s u := by unfold cap; omega
  have hd : width s u+width s u+(m+m)+1 ≤ cap s u := by unfold cap; omega
  have h₁ := hp.run hB hA hc hc
  have h₂ := hp.run hA hB hc hc
  have h₃ := hp.run hL hC hd hc
  have h₄ := hp.run (product_height hL hC) hR (by unfold cap; omega) hd
  have f := left (k:=k) (encoded A) (encoded B)
  have g := right (k:=k) (encoded A) (encoded B)
  have one := eye (k:=k) A B
  have h₅ := ((one.pair ((g.pair f).seq h₁)).seq (sub _ _))
  have h₆ := ((one.pair ((f.pair g).seq h₂)).seq (sub _ _))
  have child := he.runs hs hy ((ha.update hb).part i j)
  have plug := (((residual hp hm hA hB).seq (crop _ i j)).seq child).seq (paste _ j i)
  have post := ((((h₅.pair plug).seq h₃).pair h₆).seq h₄)
  exact f.pair ((g.pair post).seq (add _ _))

theorem doubled {P : MM.Product ℚ (m+m) (m+m) (m+m) (L*(m+m)*(m+m))}
    (hp : Products P s u k) (he : Certified E s u k)
    (hm : m+m ≤ s) (hm' : 0 < m) :
    Certified (Gauss.double (L:=L) P E hm') s u k := by
  refine ⟨Sequential.four he.sweeps,?_⟩
  intro r Y A hs hy ha
  have start : Runs k (tree (zeroCode (K:=ℚ) (X:=Sq ℚ (m+m)) (m:=m+m) (n:=m+m)).program)
      (encoded A) (encoded (0 : Sq ℚ (m+m))) :=
    ⟨charged.of_free (fun _ => rfl),zero_value A⟩
  have b₀ : Sequential A 0 := Sequential.zero A
  have b₁ : Sequential A (Gauss.update E.inv false false A 0) := b₀.next he.sweeps false false
  have b₂ : Sequential A (Gauss.update E.inv true false A _) := b₁.next he.sweeps true false
  have b₃ : Sequential A (Gauss.update E.inv false true A _) := b₂.next he.sweeps false true
  have q₀ := (copy _).pair start
  have q₁ := q₀.seq (update_run hp he hm hs hy ha b₀ false false)
  have q₂ := q₁.seq (update_run hp he hm hs hy ha b₁ true false)
  have q₃ := q₂.seq (update_run hp he hm hs hy ha b₂ false true)
  have q₄ := q₃.seq (update_run hp he hm hs hy ha b₃ true true)
  exact q₄.seq (right _ _)

theorem loosen {E : Engine ℚ m a} (h : Certified E s u k) (he : a ≤ t) :
    Certified (E.loosen he) s u k :=
  ⟨h.sweeps,fun hs hy ha => h.runs hs hy ha⟩

theorem change_side {n : ℕ} (hd : m=n) (hc : a=t)
    {e : Engine ℚ m a = Engine ℚ n t} (h : Certified E s u k) :
    Certified (e.mp E) s u k := by
  subst n t; exact h

def Supports (P : Scheme ℚ s L) (u k : ℕ) : Prop :=
  ∀ j (hj : 0 < j) (hs : j ≤ s), Products (P.products j hj hs) s u k

theorem powered {P : Scheme ℚ s L} (hp : Supports P u k)
    (hk : width s u ≤ k) (j : ℕ) (hs : 2^j ≤ s) :
    Certified (Gauss.power P j hs) s u k := by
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

end WLMI.GaussBits
end
