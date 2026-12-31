import Rank2.Forest.ExposureLabels

/-! The avoidance subroutine simultaneously preserves the
old windows and specializes the next small-chart coordinate. -/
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
variable {J : Finset (Fin 6)} {l : Fin 6} {s : K} {P : ℕ[X]}

abbrev Picker (d m : ℕ) := Fast.Avoid d (count m) degree

def batch (F : Fin (count m) → Slice m) (k : ℕ) (hd : Enough d) :
    Code (Desk d m k) (Both (Point d) (Table (Fin (count m)) Coefficients)) :=
  .pair .fst (.tab (fun p => (F p).produce k hd))

def batchW (m k : ℕ) := count m * (sliceW k+2)

theorem sub_ge (k h : ℕ) : h ≤ sliceH k h :=
  (Book.readH_ge ..).trans (le_max_left ..)

theorem batch_ok (e : Data g h z u D) (F : Fin (count m) → Slice m) (hd : Enough d) :
    Cost g (batch F k hd) (entry z u D)
      (z,fun p => (F p).poly D.flat (front z hd))
      (batchW m k) (sliceH k h) := by
  have ht := Cost.table (fun p => slice_ok e (F p) hd)
  rw [Fintype.card_fin] at ht
  exact (e.fst.pair ht).weaken (by rw [Nat.zero_add]; exact le_rfl) (max_le (sub_ge ..) le_rfl)

def chooseF (f : Picker d m) (G : Roads m) (S : Schedule m) (hs : S.card ≤ 16*m)
    (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6) (k : ℕ) (hd : Enough d) :
    Code (Desk d m k) Scalar :=
  .seq (batch (plan G S hs σ J l) k hd) f

def chooseW (m k w : ℕ) := batchW m k+w
def chooseH (P : ℕ[X]) (m k h : ℕ) := max (sliceH k h) (P.eval (h+count m+sliceH k h))

theorem choose_ok {f : Picker d m} (hf : Fast.Avoids f w P) (G : Roads m)
    (hs : S.card ≤ 16*m) (σ : Fin 6 → Fin m) (J : Finset (Fin 6)) (l : Fin 6)
    (hd : Enough d) (e : Data g h z u D) :
    Yields g (chooseF f G S hs σ J l k hd) (entry z u D)
      (fun s => s ∈ Set.range z ∧ Chosen G S D.flat σ J (front z hd) l s)
      (chooseW m k w) (chooseH P m k h) := by
  let F := plan G S hs σ J l
  let A := fun p => (F p).poly D.flat (front z hd)
  have hh := batch_ok e F hd
  obtain ⟨s,hc,hs',hp⟩ := hf K g h (sliceH k h) z A e.symbols hh.low.2
  have h₀ : height g s ≤ h := by
    obtain ⟨i,he⟩ := hs'; rw [←he]; exact e.symbols.2 i
  have hu := h₀.trans ((sub_ge k _).trans (le_max_left _ (P.eval (h+count m+sliceH k h))))
  exact ⟨s,⟨Code.seq_meets hh.run hc,hu⟩,hs',chosen hs (front z hd) hp⟩

end Rank2.Expose.Device

