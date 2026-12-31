import Rank2.Forest.ExposureChoose

/-! Each current matrix is certified against the original
instance at an absolute point of linear height. The ledger
factors are bounded separately from the cost of reading a sum. -/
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

open Internal.Bridge (spike)

def coordinateH (i h : ℕ) := i*(h+3)+2
def absoluteH (m h : ℕ) := coordinateH (12*m) h + h

def Free (D : Book m k K) (i : ℕ) :=
  ∀ l : Fin k, i%k ≤ l.val → D.empty l

structure Stored (g : Gauge K) (h j : ℕ) (z : Fin d → K) (a : Left m K) (C : Mid m K)
    (b : Right m K) (i : ℕ) (u : Fin m → K) (D : Book m k K) : Prop where
  limit : Bridge.Limit g h (absoluteH m h) j a C b
  alphabet : Stage.Alphabet g h z
  coords : Stage.Bounded g (coordinateH i h) u
  ledger : Low g (Book.factorH j) (Ledger m k) D.pack
  current : Current a C b u D.flat
  time : i ≤ 12*m

structure State (g : Gauge K) (h j : ℕ) (z : Fin d → K) (a : Left m K) (C : Mid m K)
    (b : Right m K) (i : ℕ) (u : Fin m → K) (D : Book m k K) : Prop extends
    Stored g h j z a C b i u D where
  free : Free D i

omit [DecidableEq K] in
theorem Current.update {s : K} (hc : Current a C b u M)
    (hr : Resolves M.mid (scales (spike r s)) R)
    (hz : M.lhs*R*M.rhs = 0) :
    Current a C b (u+spike r s) (M.update r s) := by
  obtain ⟨T,ht,he,rfl⟩ := hc
  have h' : Resolves (advance C T) (scales (spike r s)) R := hr
  have h₁ := ht.compose h'
  rw [←scales_add] at h₁
  refine ⟨_,h₁,?_,Surface.update_point h' _ _⟩
  change moveL C T a * R * moveR C T b = 0 at hz
  rw [move_transfer,he,hz,add_zero]

variable {s : K} {l : Fin k}

namespace Stored
variable (e : Stored g h j z a C b i u D)
include e

omit [DecidableEq K] in
theorem sizes : h+2 ≤ absoluteH m h ∧ absoluteH m h ≤ j ∧ j ≤ Book.factorH j ∧
    coordinateH i h ≤ absoluteH m h := by
  have hh := e.limit.diff
  have hi := Nat.mul_le_mul_right (h+3) e.time
  exact ⟨e.limit.coords,by omega,le_max_left ..,by unfold absoluteH coordinateH; omega⟩

omit [DecidableEq K] in
theorem bounded : Stage.Bounded g (absoluteH m h) u :=
  fun i => (e.coords i).trans e.sizes.2.2.2

omit [DecidableEq K] in
theorem small : Small g j D.flat := by
  obtain ⟨R,hr,_,he⟩ := e.current
  rw [he]; exact e.limit.point e.bounded hr

omit [DecidableEq K] in
theorem data : Data g (Book.factorH j) z u D := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := e.sizes
  exact ⟨by omega,⟨e.alphabet.1,fun i => (e.alphabet.2 i).trans (by omega)⟩,
    fun i => (e.bounded i).trans (by omega),e.ledger⟩

omit [DecidableEq K] in
theorem blank : State g h j z a C b i u (Book.blank D.flat k) := by
  have hh := e.sizes
  have hw : Current a C b u (Book.blank D.flat k).flat := by rw [Book.blank_flat]; exact e.current
  exact ⟨⟨e.limit,e.alphabet,e.coords,
    (Book.low_blank e.small (by omega) k).mono hh.2.2.1,hw,e.time⟩,
    fun _ _ => Book.blank_empty _ _⟩

theorem change (hi : i < 12*m) (hl : D.empty l) (hs : s ∈ Set.range z)
    (hr : Resolves D.flat.mid (scales (spike r s)) R)
    (hz : D.flat.lhs*R*D.flat.rhs = 0) :
    Stored g h j z a C b (i+1) (u+spike r s) (D.record l r s) := by
  obtain ⟨o,rfl⟩ := hs
  have hh := e.sizes
  have hs' := e.alphabet.2 o
  refine ⟨e.limit,e.alphabet,?_,Book.low_record e.ledger (Book.factors_low e.small
    (hs'.trans (by omega)) r),?_,hi⟩
  · intro p
    have ge : coordinateH (i+1) h = coordinateH i h + h + 3 := by unfold coordinateH; ring
    rw [ge]
    by_cases hp : p = r
    · subst p
      rw [Pi.add_apply,Bridge.spike_apply,ite_eq_left rfl]
      exact height_op .add (e.coords _) hs'
    rw [Pi.add_apply,Bridge.spike_apply,ite_eq_right hp,add_zero]
    exact (e.coords _).trans (by omega)
  rw [Book.flat_record hl]
  exact e.current.update hr hz

end Stored
end Rank2.Expose.Device

