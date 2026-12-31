import Rank2.Forest.Retry
import Rank2.Forest.AllowanceWork

/-! A single linear tariff for all scales in a retry. The initialization
part pays for old conditions and the lazy strip provider. The variable
part pays for the strip width. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Allowance Polynomial
open scoped Classical

structure Prices where
  flat : ℕ
  unit : ℕ

def Prices.bill (p : Prices) (s : ℕ) := 40000000*(p.flat + (s+1)*p.unit)

theorem Prices.monotone (p : Prices) : Monotone p.bill := by
  intro s t h
  unfold bill
  gcongr

structure Pays (p : Prices) (r M w : ℕ) (cost : ℕ → ℕ) : Prop where
  overhead : 128*Circuit.overhead*(M*(w+2)) ≤ p.flat
  each : clock r M ≤ p.unit
  fetch : ∀ t, cost t ≤ p.flat+(t+1)*p.unit

variable {A : Wire} {m n s w d h U R M r b t : ℕ} {J T K H : Type}
    [Field K] [DecidableEq K] {a : A K} {g : Gauge K}
    {x : Fin m → K} {cost : ℕ → ℕ} {p : Prices}
    {P : Palette m J T K} {E : Engine d m J}
    {q : Depot A m J T} {F : Atlas m H} {c : J}
    {z : Fin d → K} {l : List (Test (Key m J T))} {Z : Code A (Point d)}
    {ε D : ℝ} {X Y : ℕ[X]}

theorem Pays.swept (hp : Pays p r M w cost) (ht : t ≤ 3*s) :
    sweep r M w t ≤ 3*(p.flat + (s+1)*p.unit) := by
  have he : sweep r M w t = 128*Circuit.overhead*(M*(w+2)) + width t * clock r M := by
    unfold sweep clock
    generalize Circuit.overhead = C
    ring
  have hn : width t ≤ 3*(s+1) := by unfold width; omega
  have hq := Nat.add_le_add hp.overhead (Nat.mul_le_mul hn hp.each)
  rw [he]
  exact hq.trans (by rw [Nat.mul_assoc 3]; omega)

theorem compare_price (m e : ℕ) (he : 1 ≤ e) :
    detectW e m ≤ 10000000*(m*e) := by
  unfold detectW checkW pairW
  nlinarith only [Nat.mul_le_mul_left m he]

theorem tariff {u : Allowance} (hp : Pays p r u.M u.read cost)
    (hu : Cheap u r ε D) (hm : 3072*m ≤ u.U)
    (hs : u.size = min m (3*s)) (X Y : ℕ[X]) :
    Tariff m s (u.budget ε D X Y) cost (p.bill s) := by
  have ht : u.size ≤ 3*s := hs.trans_le (min_le_right ..)
  have hb := hp.swept ht
  refine ⟨?_,hm,?_,?_,?_,?_⟩
  · intro v hv hv'
    exact le_trans (le_min hv hv') hs.symm.le
  · intro v hv
    have hv' : v+1 ≤ 3*(s+1) := by change v ≤ u.size at hv; omega
    refine (hp.fetch v).trans ((Nat.add_le_add_left (Nat.mul_le_mul_right p.unit hv') _).trans ?_)
    rw [Nat.mul_assoc 3]
    unfold Prices.bill
    omega
  · refine (Nat.mul_le_mul_left _ (hu.rate_le.trans hp.each)).trans ?_
    unfold Prices.bill
    omega
  · have hl : 1 ≤ u.limit := by unfold Allowance.limit; omega
    have hc := compare_price m u.limit hl
    have hh := (Nat.mul_le_mul_right u.limit (show m ≤ u.U+1 by omega)).trans
      (hu.read_le.trans hb)
    exact hc.trans ((Nat.mul_le_mul_left _ hh).trans (by unfold Prices.bill; omega))
  · exact hu.full_le.trans (hb.trans (by unfold Prices.bill; omega))

def reserve (M U m n s w h t b : ℕ) : Allowance :=
  ⟨M,U,min m (3*s),n+2,w,h,t,b⟩

theorem affordable (hε : 0 < ε) (hD : 0 < D) (ht : b ≤ t)
    (hM : 2*width m ≤ M) (hu : U+1 ≤ M) (hw : w+2 ≤ M) (n s h : ℕ) :
    Cheap (reserve M U m n s w h t b) (n+2+1+boost ε D M M) ε D := by
  refine uniform hε hD ⟨ht,?_⟩ rfl hu hw le_rfl
  simp only [reserve,width]
  unfold width at hM
  omega

variable [Fintype J]

theorem setup_budget (ε : ℝ) (hε : 0 < ε) (hD : 0 < D)
    (hE : Built E M U ε D X Y) (X₀ : ℕ[X]) (hX : ∀ i, peak i X Y ≤ X₀.eval (envelope i))
    (hM : 2*width m ≤ M) (hJ : Fintype.card (Palette.East m J) ≤ M)
    (hm : 3072*m ≤ U) (hu : U+1 ≤ M) (hw : w+2 ≤ M)
    (hp : Pays p (n+2+1+boost ε D M M) M w cost) (hn : m ≤ 2^n)
    (hq : Delayed g q a P x w h cost) (hz : Stage.Alphabet g b z)
    (hZ : Run.Meets (Z.run (height g) a) z 0 0) (ht : b ≤ t)
    (hx : Stage.Bounded g t x) (hv : Preserve F c P l) (hl : weight l + 653*m ≤ U) :
    Setup E g t n U (X₀.eval (M+U+m+(n+2)+h+t+b)) cost p.bill F c P x l Z q a z := by
  refine ⟨hx,hv,hn,hl,p.monotone,?_⟩
  intro s
  let u := reserve M U m n s w h t b
  have he := affordable hε hD ht hM hu hw n s h
  have hj := hq.stock (b := u) hx hJ ε D X Y
  refine ⟨u.budget ε D X Y,he.okay.rated hε hD hE,he.okay.limits _ _ _ _,
    (hX u).trans (eval_mono _ ?_),rfl,tariff hp he hm rfl X Y,hj,hZ,hz⟩
  unfold envelope u reserve
  simp only
  omega

end Rank2.Forest.Retry
