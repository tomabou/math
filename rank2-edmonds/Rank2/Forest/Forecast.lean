import Rank2.Forest.PredictionCode
import Rank2.Forest.Collapse
import Rank2.Forest.Bank
import Rank2.Internal.Price

/-!
# Materializing the predicted rows of an entire forest
The parent map is combinatorial. It is first stored in a table, so a
doubling round never needs to recompute it.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal PathCode Code Run

variable {A : Wire} {m w h n : ℕ} {K H : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {x : A K} {C : Mid m K} {b : Right m K}
    {f : Bank A (Line m) (Line m)} {r : Bank A (Line m) Unit}
    {F : Atlas m H}

def Charge.Covers.parent (h : Charge.Covers F) (i : Fin m) :=
  if hi : F.active i then (F.tree (h.owner i hi)).parent i else i

theorem Charge.Covers.parent_on (h : Charge.Covers F) (t : H) (i : Fin m)
    (hi : F.set t i = true) : h.parent i = (F.tree t).parent i := by
  have ha := h.inside t i hi
  rw [parent,dite_eq_left ha,h.unique (h.owner_mem i ha) hi]

def levels (m : ℕ) := Nat.log 2 (width m) + 1

theorem levels_bound (m : ℕ) : m ≤ 2^levels m :=
  (Nat.le_add_left m 1).trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (width m)).le

theorem levels_upper (m : ℕ) : 2^levels m ≤ 2*width m := by
  rw [levels,pow_succ',mul_le_mul_iff_right₀ (by decide : 0 < 2)]
  exact Nat.pow_log_le_self _ (by unfold width; omega)

namespace Forecast
open PredictionCode

abbrev Rows (m : ℕ) := Table (Fin m) (Point 2)

def setup (p : Fin m → Fin m) (f : Bank A (Line m) (Line m))
    (r : Bank A (Line m) Unit) : Access (Both A (Parent m)) m where
  parents := .snd
  root := fun i => .flag (decide (p i = i))
  vertex := fun i k => .seq .fst (r (i,k) ())
  ancestor := fun i k => .seq .fst (r (p i,k) ())
  down := fun i k l => .seq .fst (f (p i,k) (i,l))
  up := fun i k l => .seq .fst (f (i,k) (p i,l))

def create (p : Fin m → Fin m) (f : Bank A (Line m) (Line m))
    (r : Bank A (Line m) Unit) : Code A (Rows m) :=
  .keep (.tab fun i => .addr (p i)) (predict (setup p f r) (levels m))

def cost (m w : ℕ) := m*3 + (tableWork m (levels m) w + rowWork m w)
def high (m h : ℕ) := 2*width m*(20*h+51)+h+7

theorem setup_ready (p : Fin m → Fin m) (hf : Delivers g f x C w h)
    (hr : Delivers g r x b w h) (hw : 1 ≤ w) :
    Ready g (setup p f r) (x,p) p C b w h := by
  have hb := hr.before (B := Parent m) p
  have hC := hf.before (B := Parent m) p
  exact ⟨⟨rfl,Nat.zero_le _,Nat.zero_le _⟩,
    fun i => (Cost.flag (A := Both A (Parent m)) g (x,p) (decide (p i = i))).run.weaken hw (Nat.zero_le _),
    fun i k => hb (i,k) (),fun i k => hb (p i,k) (),
    fun i k l => hC (p i,k) (i,l),fun i k l => hC (i,k) (p i,l)⟩

theorem predict_low {p : Fin m → Fin m} {D : Access A m}
    (hD : Ready g D x p C b w h) :
    Cost g (predict D (levels m)) x (measured p C b (levels m))
      (tableWork m (levels m) w + rowWork m w) (high m h) := by
  have hh : tableHeight (levels m) h ≤ 2*width m*(20*h+51) :=
    Nat.mul_le_mul_right _ (levels_upper m)
  refine ⟨(hD.predict_meets _).weaken le_rfl (by unfold high; omega),?_⟩
  intro i j
  have hl := Products.accumulated_height (g := g) (fun k => (hD.one_label k).small)
    p (levels m) i
  rw [show 20*h+49+2=20*h+51 by omega] at hl
  have hu : height g (values p C b (levels m) i) ≤ 2*width m*(20*h+51) :=
    (Nat.le_add_right _ 2).trans (hl.trans hh)
  exact (height_mul hu (TwoCode.perp_gives (hD.vertex i) j).small).trans (by unfold high; omega)

theorem created (p : Fin m → Fin m) (hf : Delivers g f x C w h)
    (hr : Delivers g r x b w h) (hw : 1 ≤ w) :
    Cost g (create p f r) x (measured p C b (levels m)) (cost m w) (high m h) := by
  have hc := Cost.table (fun i => Cost.addr g x (p i))
  rw [Fintype.card_fin] at hc
  exact (hc.keep (predict_low (setup_ready p hf hr hw))).weaken le_rfl (by omega)

theorem on_tree {y : Code A (Rows m)} {hF : Charge.Covers F}
    (hy : Cost g y x (measured hF.parent C b (levels m)) 0 h)
    (t : H) {i : Line m} (hi : F.set t i.1 = true) :
    Gives g (.atIdx (.atIdx y i.1) i.2) x ((F.tree t).predicted C b () i) 4 h := by
  have he := (hy.get i.1).get i.2
  rw [measured_eq (hF.parent_on t) (levels_bound m) hi] at he
  exact ⟨he.run,he.low⟩

end Forecast
end Rank2.Forest
