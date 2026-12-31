import Rank2.Forest.ExposureOpening

/-! Starting from the original unshifted surface and
a blank ledger. No nonzero datum needs to be synthesized. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Expose.Device
open Internal Internal.Cut Play
open Pencil Transfer
open scoped Classical

variable {m d k i j n w h c b' U : ℕ} {K : Type} [Field K] [DecidableEq K]
  {a : Left m K} {C R : Mid m K} {b : Right m K} {x y r t : Fin m}
  {g : Gauge K} {z : Fin d → K} {u : Fin m → K} {D : Book m k K}
  {G : Roads m} {S : Schedule m} {σ : Fin 6 → Fin m} {M : Surface m K}
open Polynomial
variable {P : ℕ[X]}

def origin (d m : ℕ) : Code (DenseRaw d m) (Point m) :=
  .tab (fun _ => .lit false)

def prepare (d m k : ℕ) : Code (DenseRaw d m) (Desk d m k) :=
  let raw := Code.seq (.arg : Code (DenseRaw d m) _) .fst
  .pair (.seq raw .fst) (.pair (origin d m)
    (Book.startup k ((raw.seq .snd).seq (Dense.load m))))

def prepareW (m k : ℕ) := m*3+(Dense.area m 4+k*(Book.zeroW m+2))

def blank (k : ℕ) (a : Left m K) (C : Mid m K) (b : Right m K) :=
  Book.blank (Surface.initial a C b) k

theorem origin_ok (g : Gauge K) (X : DenseRaw d m K) :
    Cost g (origin d m) X (0 : Fin m → K) (m*3) 2 := by
  have hh := Cost.table (p := fun _ : Fin m => (Code.lit false : Code (DenseRaw d m) _))
    (v := (0 : Fin m → K)) (fun _ => Cost.lit g X false)
  rw [Fintype.card_fin] at hh
  exact hh

theorem prepare_ok (e : Admissible g h z a C b) (k : ℕ) :
    Cost g (prepare d m k) (normalized z a C b) (entry z 0 (blank k a C b))
      (prepareW m k) h := by
  have ha := (Cost.arg e.low).left
  have hc := ha.right.seq (Dense.load_ok e.low.1.2.1 e.low.1.2.2.1 e.low.1.2.2.2 e.bound)
  have hh := ha.left.pair ((origin_ok g (normalized z a C b)).pair (Book.startup_ok hc k))
  exact hh.weaken (by unfold prepareW; omega) (by have := e.bound; omega)

omit [DecidableEq K] in
theorem begins (e : Admissible g h z a C b) (hm : Marked (Rect.normal a C b)) (k : ℕ) :
    Opening (blank k a C b).flat := by
  rw [blank,Book.blank_flat]
  exact ⟨e.pairwise,e.active,e.prime,e.linked,hm⟩

theorem firstState (e : Admissible g h z a C b)
    (hl : Bridge.Limit g h (absoluteH m h) j a C b) (k : ℕ) :
    State g h j z a C b (6*0) 0 (blank k a C b) := by
  have hc := prepare_ok e k
  have hj : h ≤ Book.factorH j := by
    have := hl.coords; have := hl.diff
    exact le_max_of_le_left (by omega)
  refine ⟨⟨hl,e.alphabet,?_,(hc.low.2.2).mono hj,?_,by omega⟩,
    fun _ _ => Book.blank_empty _ _⟩
  · rw [coordinateH,Nat.mul_zero,zero_mul,zero_add]
    exact (origin_ok g (normalized z a C b)).low
  refine ⟨0,Plain.scaled_zero _,by simp,?_⟩
  rw [blank,Book.blank_flat,Surface.point_zero]
  rfl

def totalW (f : Gear d m k) := prepareW m k + (startW f + reserve m k)

theorem compile (f : Gear d m k) (x₀ : Fin m) (j : ℕ → ℕ)
    (hl : ∀ {K : Type} [Field K] [DecidableEq K] {g : Gauge K} {h : ℕ} {z : Fin d → K}
      {a : Left m K} {C : Mid m K} {b : Right m K}, Admissible g h z a C b →
      Bridge.Limit g h (absoluteH m h) (j h) a C b)
    (hp : ∀ h, max h (capH f (j h)) ≤ P.eval (h+d+m)) :
    ∃ q : Exposer d m, ExposeCorrect q (totalW f) P := by
  obtain ⟨p,hp'⟩ := startup f x₀
  refine ⟨(prepare d m k).seq p,?_⟩
  intro K _ _ g h z a C b e _ hm _
  have hs := hp' (firstState e (hl e) k) (begins e hm k)
  exact (Yields.seq (prepare_ok e k) hs).weaken le_rfl (hp h)

end Rank2.Expose.Device

