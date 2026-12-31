import Rank2.Device.Indices.Batch
import Rank2.Device.Indices.Frames
import Rank2.Device.Indices.Intervals
import Rank2.Device.Indices.Extension
import Rank2.Device.Indices.Storage

/-!
A common affine envelope for the listed address families at every
retained dimension. The input dimension header counts even empty arrays.
The parameters c and Q are the alphabet coefficient and a fixed scale
offset. They may be chosen independently of n, p, m.
-/
set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 8192
set_option exponentiation.threshold 10000
namespace Rank2.Device.Indices
open Online Online.Address Assembly
variable {n p m r c Q L b : ℕ}

def word (c Q L : ℕ) := 8192 * (L + c.size + Q.size + 16)

/-- Individual upper bounds in bits. The phase entries include the
mutable logbook addresses, subject to the displayed stage guards.
No quantifier here ranges over the private arithmetic of arbitrary ECs. -/
structure Scope (m c Q b : ℕ) : Prop where
  size : m.size+16 ≤ b
  alphabet : (capacity c m).size ≤ b
  alphabetSquare : 2*(capacity c m).size ≤ b
  degree : ∀ i ≤ (OnlineTower.depth (capacity c m)).val, 2^i ≤ b
  workInput : ∀ {T : Type} (z : Vector T (capacity c m)) (X : Buf m T),
    Keyed b (Rank2.Extension.Request (capacity c m) m) (OnlineExtension.encode z X).val
  dyadic : ∀ h l w, Interval (OnlineLocal.levels m) h l w → (l+w).size ≤ b
  dyadicNext : ∀ h l w, Interval (Forest.levels m) h l w → (l+w).size ≤ b
  denseOrdinal : ∀ {I : Type} [Address I] [Numbered I] [Fintype I],
    span I ≤ 16*width m → Labels I b
  sheet : ∀ {p : ℕ} (Y : Forest.Memory m p) (i : Y.nodes),
    (@key _ (Forest.QueueOrder.orderKey Y) i).size ≤ b
  pivot : ∀ {p : ℕ} {s : Forest.Epoch.Lane m p}
    (_v : UniformForest.Interior.Resident s) {l : Forest.Thin.Choice (Line m)},
    Function.Injective (Forest.Epoch.Swing.pivot s l) →
    ∀ B : Support m,
      (span (Forest.Frame.Program.Cells
        (Forest.Space.Slots B (Forest.Epoch.Swing.pivot s l)) (Line m))).size ≤ b
  lower : ∀ {x e : ℕ}, x ≤ width m → e ≤ 3200 → (x^e).size ≤ b
  upper : ∀ i ≤ 4096, ((Online.Batch.scale Q m).val^i).size ≤ b
  panel : ∀ i ≤ 400, ((OnlinePivot.measure Q m).val^i).size ≤ b
  directory : let r := (Online.Batch.scale Q m).val
    (span (Large.Keys.Short r × Large.Keys.Short r)).size ≤ b
  dispatch : ∀ n ≤ m, ∀ x ≤ m, ∀ i ≤ n,
    let v := capOnes (x-0) i
    (v.val+v.val+1).size ≤ b ∧ v.work.size ≤ b

theorem scope (hm : m.size ≤ L+3) (hb : word c Q L ≤ b) : Scope m c Q b := by
  have hw := width_size m
  have ha := capacity_bits c m
  unfold word at hb
  refine ⟨by omega,by omega,by omega,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    exact (Extension.degree hi).trans (by omega)
  · intro T z X
    obtain ⟨g,j,k,l⟩ := encode z X
    have hm' : m.size+2 ≤ b := by omega
    exact Keyed.input ⟨g.mono (by omega),j.mono hm' hm',k.mono hm' hm',l.mono hm' hm'⟩
  · intro h l w e
    exact e.localBlock.trans (by omega)
  · intro h l w e
    exact e.bundle.trans (by omega)
  · intro I _ _ _ hi
    exact labels ((Nat.size_le_size (card_span I)).trans
      ((scaled_size hi).trans (by rw [show (16:ℕ).size = 5 from rfl];omega)))
  · intro p Y i
    exact (roots (Y:=Y) i).2.2.trans (by omega)
  · intro p s v l hi B
    have h₁ := (stretched v hi).2 B
    have h₂ : (span (Line m)).size ≤ m.size+2 := product_size (Fin m) (Fin 2)
    refine (product_size _ _).trans ?_
    apply (Nat.add_le_add h₁ (sum_size _ _)).trans
    omega
  · intro x e hx he
    exact (descending hx he).trans (by omega)
  · intro i hi
    exact (batch_power rfl hi).trans (by omega)
  · intro i hi
    exact ((pow_size _ _).trans (Nat.add_le_add_right
      (Nat.mul_le_mul hi (panel_scale Q m)) _)).trans (by omega)
  · have hx := batch_scale Q m
    exact (short_pair _).trans (by omega)
  · intro n hn x hx i hi
    have hw := (clamped_steps n 0 x i hi).2.2.2.2
    have hu := Nat.size_le_size hn
    have hv := Nat.size_le_size hx
    exact ⟨hw.1.trans (by omega),hw.2.trans (by omega)⟩

theorem retained (h : (2+n+p+m).size ≤ L+3) (c Q : ℕ) :
    ∀ r ≤ m, Scope r c Q (word c Q L) :=
  fun r hr => scope ((Nat.size_le_size (show r ≤ 2+n+p+m by omega)).trans h) le_rfl

end Rank2.Device.Indices
