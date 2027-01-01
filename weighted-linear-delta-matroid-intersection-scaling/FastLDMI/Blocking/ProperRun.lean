import FastLDMI.Blocking.SweepRun

/-! Build and solve one shell. The local sparse dictionary heights
are dominated by those obtained at the physical input dimension. -/
namespace FastLDMI.Blocking.Regions
open LDMI HI Finset Frozen
noncomputable section

variable {T I R K : Type} [DecidableEq T] [DecidableEq I] [DecidableEq R]
  {F : Frozen T I R K} {d : ℕ} {t : Finset T} {s : Finset I}
  {P : Finset (Finset (V T I R))} {C D H : Finset (V T I R)}
  {x y i j : V T I R} {a : R} {b : I}

variable [Field K] [DecidableEq K] [Fintype T] [Fintype I] [Fintype R] {M : Mat (Axes T I) K}
variable {u : Family T I R K}

open Layers

variable {U : Type} [DecidableEq U] [Fintype U] {B : Stock T I R K}
  {q : Layout T I R K U} {i' j' : U} {k : ℕ} {c : V T I R} {h : ℤ}

open Emit Emit.Dir
variable {ss bb : List (V T I R)} {m w : ℕ} {a₀ : Axis (V T I R)}
    {e : V T I R ≃ Fin w}

open MM
variable {q' : Layout T I R K (Deck.Addr m)} {l : LocalTable T I R K m}

def tariff (w : ℕ) := fee (4*w) w

theorem tariff_ge (w : ℕ) : 64 ≤ tariff w := fee_ge _ _

theorem log_monotone {i j : ℕ} (h : i ≤ j) : i.log2 ≤ j.log2 := by
  by_cases a : i = 0
  · simp [a]
  exact (Nat.le_log2 (show j ≠ 0 by omega)).mpr ((Nat.log2_self_le a).trans h)

theorem fee_le {m k w : ℕ} (h : m ≤ k) : fee m w ≤ fee k w := by
  unfold fee priceAt Sparse.Step.fee Sparse.Core.fee Sparse.price Sparse.levels
  gcongr <;> apply log_monotone <;> omega

omit [DecidableEq T] [DecidableEq I] [DecidableEq R] [Field K] [DecidableEq K] in
theorem e_size (s : V T I R ≃ Fin w) : Fintype.card (V T I R) = w :=
  (Fintype.card_congr s).trans (Fintype.card_fin _)

omit [DecidableEq K] in
theorem Filled.fee_le (v : Filled F d P H B h x q' l) (s : V T I R ≃ Fin w) :
    fee m w ≤ tariff w :=
  Regions.fee_le (v.height.trans (Nat.mul_le_mul_left _ ((card_le_univ H).trans (e_size s).le)))

def proper (axis : Axis (V T I R)) (e : V T I R ≃ Fin w) (ss bb : List (V T I R))
    (A : Mat (V T I R) K) (time h : ℤ) (f : V T I R → ℤ) (x : V T I R)
    (C : Finset (V T I R)) (n : V T I R → ℕ) (L : V T I R → Packet T I R K) :=
  let z := build axis e ss bb A (2*time) h f x C n L
  let y := sweep e z.value.2 time.toNat
  (⟨y.value,1+12+z.cost+2+1+3+y.cost⟩ : Result (Packet T I R K))

private theorem charge {s t i a b k f : ℕ}
    (c : a ≤ 62000*((s+1)*(1+1)+i)*f)
    (g : b ≤ 2300000*((t+1)*(s+1)+i)*f)
    (r : f ≤ k) (u : 64 ≤ f) :
    1+12+a+2+1+3+b ≤ 2500000*((t+1)*(s+1)+i)*k := by
  have e : (s+1)*(1+1)+i ≤ 2*((t+1)*(s+1)+i) := by nlinarith
  replace c := c.trans (show _ ≤ 62000*(2*((t+1)*(s+1)+i))*f from by gcongr)
  apply le_trans (b := 2500000*((t+1)*(s+1)+i)*f) _ (by gcongr)
  simp only [mul_assoc,mul_add,add_mul,mul_one,one_mul] at c g ⊢
  omega

theorem proper_spec (axis : Axis (V T I R)) (e : V T I R ≃ Fin w)
    (f : Focus M F d P H) (t : Truth M F d P u) (r : Ready F d P u B)
    (b : ExistsCut F H) (z : splits H a) (p : Listed F P H ss bb) (x : V T I R) :
    let y := proper axis e ss bb F.A (F.atCut d H) (F.level d (tip a))
      (base F d) x (blocks F P H) (width d B) (packets d B)
    Offers d (insert H P) (renew F d P u H a) (tip a) y.value ∧
    y.cost ≤ 2500000*amount d P H*tariff w := by
  obtain ⟨⟨q,g⟩,i⟩ := prepare p f t r (F.level d (tip a)) x axis e
  rw [spent,split_dais f b z,card_singleton] at i
  obtain ⟨v,k⟩ := sweep_spec e f t r b z g (.inr ⟨b,a,z,rfl⟩)
  have c := charge (s:=H.card) (t:=d) (i:=(increase P H).card) i k (g.fee_le e) (fee_ge _ _)
  exact ⟨v,c⟩
end
end FastLDMI.Blocking.Regions
