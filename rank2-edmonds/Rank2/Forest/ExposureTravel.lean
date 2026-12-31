import Rank2.Forest.ExposurePass

/-! Supply a branch transition from the two sparse passes
and the costed six-step motion in between. -/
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
variable {A B : Request m} {P Q : Claim m} {f : Gear d m k} {l : ℕ}

def prior (G : Roads m) (P : Claim m) (S : Schedule m) (σ : Fin 6 → Fin m) : Request m :=
  withWindow (withAll (need G P) S Tag.view) σ

def arrived (G : Roads m) (P : Claim m) (S : Schedule m) (σ : Fin 6 → Fin m) :
    Request m :=
  fun K _ M => ∃ N, prior G P S σ K N ∧ Advance G S σ N M ∅ ∧ Shift σ (normal N) (normal M)

def movingW (f : Gear d m k) (i : ℕ) :=
  f.elapsed (6*(i+1)) - f.elapsed (6*i)

theorem travel (hi : i < 2*m) (hs : S.card ≤ 16*m)
    (hk : Solves f (i+1) w (arrived G P S σ)) :
    Solves f i (movingW f i + w) (prior G P S σ) := by
  obtain ⟨q,hq⟩ := hk
  obtain ⟨p,hp⟩ := f.six G hs σ hi
  refine ⟨p.seq q,?_⟩
  intro K _ _ g h j z a C b u D e hh
  obtain ⟨u',D',hc,he,ha⟩ := hp e hh.1.1.1 hh.2
  have ht := hq he ⟨_,hh,ha,ha.shift (front_inj e.alphabet.1 f.wide)⟩
  exact (Yields.seq hc ht).weaken (by unfold movingW; omega)
    (max_le (le_max_left _ _) le_rfl)

theorem flight (hi : i < 2*m) (hs : S.card ≤ 16*m)
    (hb : ∀ {K : Type} [Field K] {M N : Surface m K}, P K (normal M) →
      Saved S (normal M) (normal N) → Shift σ (normal M) (normal N) → Q K (normal N))
    (hk : Solves f (i+1) w (need G Q)) :
    Solves f i (S.card*testFee k + (testFee k + (movingW f i + (S.card*testFee k+w))))
      (need G P) := by
  apply checkAll _ Tag.view
  apply check σ
  apply travel hi hs
  apply checkAll _ Tag.view
  apply hk.infer
  intro K _ M e
  obtain ⟨⟨N,hn,ha,ht⟩,hu⟩ := e
  have hz := ha.keeps.saved hn.1.1.1.active ha.safe.active hn.1.2 hu
  exact ⟨ha.safe,hb hn.1.1.2 hz ht⟩

def bill (f : Gear d m k) (i n : ℕ) :=
  n * unitFee k + (m*m * testFee k + (f.elapsed (12*m) - f.elapsed (6*i)))

def game (f : Gear d m k) (G : Roads m) : Game m :=
  fun i n P => Solves f i (bill f i n) (need G P)

theorem flight_budget (hi : i < 2*m) (hs : S.card ≤ 16*m) (n : ℕ) :
    S.card*testFee k + (testFee k + (movingW f i + (S.card*testFee k+bill f (i+1) n))) ≤
      bill f i (m+n) := by
  have hc : S.card+1+S.card ≤ m*40 := by omega
  have ht := Nat.mul_le_mul_right (testFee k) hc
  rw [Nat.add_mul,Nat.add_mul,one_mul,mul_assoc] at ht
  have h₁ := f.elapsed_mono (show 6*i ≤ 6*(i+1) by omega)
  have h₂ := f.elapsed_mono (show 6*(i+1) ≤ 12*m by omega)
  unfold bill movingW unitFee
  rw [Nat.add_mul,Nat.mul_add m]
  omega

end Rank2.Expose.Device

