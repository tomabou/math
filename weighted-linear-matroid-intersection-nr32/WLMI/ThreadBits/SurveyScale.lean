import WLMI.ThreadBits.SurveyMixed
import WLMI.ThreadBits.SurveyJet

/-! # Joining common scales and passing quadratic data to a graph search -/
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000
namespace WLMI.ThreadBits.Scanning
open Twin (tree Instruction Value Link Program)
open WLMI.Model
variable {K X X' Y Y' U U' Z Z' : Type} [Field K] [DecidableEq K] {C : Machine K}
  {n m b k t l j i : ℕ} {a d e : Twin.Tree} {I : Link X X'} {J : Link Y Y'}
  {p : Cmd K X Y} {q : Cmd K X' Y'}


open LV
open Twin (Joint)

def Sized (C : Machine K) (b : ℕ) (x : Value K) :=
  ∃ w, w ≠ 0 ∧ C.g.short b w ∧ Good C w b x

def plus (C : Machine K) (b k : ℕ) := b+k+C.g.loss

theorem Sized.pair {x y : Value K} (hx : Sized C b x) (hy : Sized C k y) :
    Sized C (plus C b k) (.prod x y) := by
  obtain ⟨w,hw,hv,g⟩ := hx
  obtain ⟨w',hw',hv',g'⟩ := hy
  refine ⟨w*w',mul_ne_zero hw hw',C.g.times hv hv',good_prod.mpr ⟨?_,?_⟩⟩
  · intro z hz
    rw [mul_right_comm]
    exact C.g.times (g z hz) hv'
  · intro z hz
    rw [mul_assoc]
    exact C.g.times hv (g' z hz)

theorem Sized.pad {x y : Value K} (hx : Sized C b x) (hy : ∀ w, Good C w b y) :
    Sized C b (.prod x y) := by
  obtain ⟨w,hw,hv,g⟩ := hx
  exact ⟨w,hw,hv,g.pair (hy w)⟩

theorem mixedJet {A : Link X X} {B : Link Y Y} {D : Link Z Z} {W : Jet K Y Z} {f : X → Y}
    (L : Laws C) (R : RunsPair C)
    (S : Build K f t) (hs : Program (shadow C) A B S.program S.program)
    (G : Quad C (tree S.program)) (hp : Joint (shadow C) B D W W)
    (h : Easy (tree W.body) k) (x : X) (hx : Sized C b (A.repr x)) :
    JTrace C (square C b+k) (W.input S) ((convert C A).repr x) := by
  obtain ⟨w,hw,hv,hx⟩ := hx
  obtain ⟨charge,g⟩ := Quad.value G hs hw hv (x:=x) hx
  rw [(S.spec x).1] at g
  exact JTrace.input S x (convert_program hs) (C.mono charge (by unfold square;omega))
    (Easy.jet L R h hp (mul_ne_zero hw hw) (square_scale (C:=C) hv) (x:=f x) g)

end WLMI.ThreadBits.Scanning
