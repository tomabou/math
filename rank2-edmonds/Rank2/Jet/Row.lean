import Rank2.OnlineLocal.Sum
import Rank2.Dead.Target
import Rank2.Probe.Violation

/-! First orders via a sparse Krylov sequence. Only the sites of
the input direction and a single requested output site are stored. -/

set_option autoImplicit false
noncomputable section
namespace Rank2.Local
open Matrix Transfer Pencil Reach Run Polynomial
open Internal (Supported Mid)
variable {m d w : ℕ} {K I J : Type} [Field K]
variable {F : Type} [Field F] {A : Matrix I (Line m) K} {B : Mid m K} {D : Matrix (Line m) J K}
    {x y : Fin m → K} {P Q S U : Finset (Fin m)} {i j : Fin m}
    {v u a b : Line m → K} {e r : Line m} {c : K} {n k p q : ℕ}
local notation "T" => Line m

open History
variable {α β γ : Fin 2} {g : Gauge K} {h h' : ℕ} {l l' : Log m K} {H : Flat m K}
  {C : Route m} {t : Eqn m K} {o : Policy m} {U₀ : Cover m}

namespace Sweep
open Finset
open scoped Classical
variable {σ : Equiv.Perm (Line m)} {u₀ : Cover m}

open Internal Code Large Large.Flow
variable {θ : Line m → Bool} {b₁ b₂ b₃ t₁ t₂ t₃ : ℕ} {W : Wire}


abbrev Dom (S : Area m) := ↥(Lens.sites S)
abbrev Row (S : Area m) := Table (Dom S) Scalar
abbrev Base (m : ℕ) := Both (Mat (Line m) (Line m)) (Both (Point m) (Flat.Weights m))
abbrev Buf (S : Area m) := Both (Base m) (Row S)

def loss (S : Area m) := Fintype.card (Dom S)
@[simp] theorem size (S : Area m) : loss S = 2*S.card := (Fintype.card_coe _).trans (Lens.sites_count _)

def now (S : Area m) (v : T → K) (i : Dom S) := v i.val

theorem next_at (hx : Within S x) (n : ℕ) (e : T) :
    jet B x a (n+1) e = ∑ j : Dom S, now S (jet B x a n) j * x j.val.1 * B j.val e := by
  rw [jet_next]
  simp only [now,vecMul,scales,dotProduct]
  simp only [show ∀ i : T, ∑ j : T, jet B x a n j * diagonal (fun k : T => x k.1) j i =
    jet B x a n i * x i.1 from fun i => vecMul_diagonal _ _ i]
  symm
  refine (sum_finset_coe (fun i : T => jet B x a n i * x i.1 * B i e) (Lens.sites S)).trans ?_
  apply sum_subset (subset_univ _)
  intro i _ hi
  have hz : x i.1 = 0 := not_not.mp fun hn => hi (Lens.sites_mem.mpr (hx _ hn))
  rw [hz,mul_zero,zero_mul]

def start (S : Area m) (θ : T → Bool) : Code (Base m) (Buf S) :=
  .pair .arg (.tab fun i =>
    if θ i.val then .atIdx (.seq .snd .snd) i.val else .lit false)

def term (S : Area m) (e r : Dom S) : Code (Buf S) Scalar :=
  .mul (.mul (.atIdx .snd r) (.atIdx (.seq .fst (.seq .snd .fst)) r.val.1))
    (.get (.seq .fst .fst) r.val e.val)

def move (S : Area m) : Code (Buf S) (Buf S) :=
  .pair .fst (.tab fun e => .fixedSum (term S e))

def baseW (q : ℕ) := q*4
def rowW (q : ℕ) := q*(11*q+3)

structure Smooth (g : Gauge K) (v : I → K) (h : ℕ) : Prop where
  exists_den : ∃ d, d ≠ 0 ∧ ValidScale g h d ∧ ∀ i, Fits g d h (v i)

theorem Smooth.mono {v : I → K} (hv : Smooth g v h) (hh : h ≤ h') : Smooth g v h' := by
  obtain ⟨d,hd,he,hf⟩ := hv.exists_den
  exact ⟨_,hd,he.mono hh,
    fun i => (hf i).mono hh⟩

theorem Smooth.bound {v : I → K} (hv : Smooth g v h) (i : I) : height g (v i) ≤ h+2 := by
  obtain ⟨_,_,_,hf⟩ := hv.exists_den
  exact (hf i).height_le

theorem setup [Fintype I] {v : I → K} (hv : ∀ i, height g (v i) ≤ h) :
    Smooth g v (h*Fintype.card I) := ⟨Fits.common hv⟩

end Sweep
end Rank2.Local
