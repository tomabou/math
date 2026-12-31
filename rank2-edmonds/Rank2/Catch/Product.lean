import Rank2.Internal.PeelIndex

/-!
# Accumulation along the packed walk

Each turn reads the current vertex and assigned row from charged
tables. Compare the vertex with the row's first endpoint and invert
the stored multiplier only on a reversed row. The walk is confined
to dead coordinates, so a pin is never read.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Local.Chase
open History Internal Large Large.Flow
variable {m n k w h h' : ℕ} {K : Type} [Field K] [DecidableEq K]
  {l : Log m K} {g : Gauge K} {W : Wire} {x₀ : W K}
  {raw : Code W (Flat.Weights m)} {val : Line m → Code W Scalar}
  {v : Line m → K} {e : Line m}

def depth (m : ℕ) := Nat.log 2 (2*m)+1
def testW (m w : ℕ) := 2*w+12*depth m+5
def testH (m h : ℕ) := 2*h+2*m*(h+8)+8

namespace Paid

def turn (k : ℕ) : Code (Bench W m) Scalar :=
  let r := row (W:=W) (m:=m) k
  let z := weights.read r
  .cond (Peel.Machine.same (vertex k) (.read (headers.seq .snd) r)) z (.divide (.lit true) z)

theorem turn_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (he : e ∉ l.flat.live) (hk : k < 2*m) :
    Cost g (turn k) (bench x₀ l e) (step l (jump l.page e k)) 25 (h+5) := by
  let i := jump l.page e k
  let r := pick l.page i
  obtain ⟨o,ho⟩ := located hl (jump_off hl he k)
  have hx := vertex_ok hl x₀ e hk.le
  have hy := row_ok hl x₀ e hk
  have ht := Peel.Machine.same_ok hx ((headers_ok g x₀ l e).right.read hy)
  have hw := (weights_ok hr e).read hy
  have heq : l.page.recs r = some o := ho
  have hor : (graph l.page).left (encode m r) = encode m o.ends.l := by
    rw [graph_left,lft,heq]
  have hval : cash l (encode m r) = l.raw r := by simp [cash]
  change Tests g _ _ (encode m i = (graph l.page).left (encode m r)) _ _ at ht
  change Cost g _ _ (cash l (encode m r)) _ _ at hw
  rw [hor,Equiv.apply_eq_iff_eq] at ht
  rw [hval] at hw
  simp only [step,ho,coeff]
  by_cases hi : i = o.ends.l
  · rw [ite_eq_left hi]
    exact (ht.pos hi hw).weaken (by decide) (by omega)
  rw [ite_eq_right hi,←one_div]
  exact (ht.neg hi ((Cost.lit _ _ true).divide hw)).weaken (by decide) (by omega)

def product (k : ℕ) : ℕ → Code (Bench W m) Scalar
  | 0 => .lit true
  | n+1 => .mul (product k n) (turn (k+n))

theorem product_ok (hl : l.Sound g h') (hr : Cost g raw x₀ l.raw 0 h)
    (he : e ∉ l.flat.live) (hn : k+n ≤ 2*m) :
    Cost g (product k n) (bench x₀ l e) (gain l (jump l.page e k) n)
      (26*n+1) (n*(h+8)+2) := by
  induction n with
  | zero =>
    rw [product,gain_zero,Nat.zero_mul]
    exact Cost.lit _ _ true
  | succ n ih =>
    rw [product,gain_add,gain_one,←jump_add]
    exact ((ih (by omega)).mul (turn_ok hl hr he (by omega))).weaken
      (by omega) (by rw [Nat.succ_mul];omega)

end Paid
end Rank2.Local.Chase
