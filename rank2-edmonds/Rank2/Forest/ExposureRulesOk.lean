import Rank2.Forest.ExposureTravel

/-! Realize the comparison rules in the charged machine.
The dense final verification is reserved even on paths which
terminate at a smaller witness. -/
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

theorem bill_mono (f : Gear d m k) (i : ℕ) (h : n ≤ l) :
    bill f i n ≤ bill f i l := Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _

theorem bill_add (f : Gear d m k) (i l n : ℕ) :
    bill f i (l+n) = l*unitFee k+bill f i n := by
  unfold bill; rw [Nat.add_mul,add_assoc]

theorem test_le (k : ℕ) : testFee k ≤ unitFee k := by unfold unitFee; omega
theorem ask_le (k : ℕ) : askFee k ≤ unitFee k := Nat.le_add_right _ _

theorem conclude (x y r : Fin m)
    (he : ∀ {K : Type} [Field K] {W : Cells m K}, P K W →
      (∃ k, Whole W k) ∨ Roots W x y r) :
    game f G i n P := by
  apply Solves.pay (w := m*m*testFee k + 0) _ (by unfold bill; omega)
  apply densePass
  refine ⟨reply (incumbent d m k) x y r,?_⟩
  intro K _ _ g h j z a C b u D e hh
  exact (final_ok e.data e.current hh.1.1 hh.2 (x := x) (y := y) (r := r) (he hh.1.2)).weaken
    (by unfold reserve; omega) (by unfold capH; dsimp only; omega)

theorem good_window (G : Roads m) (σ : Fin 6 → Fin m) (P : Claim m) :
    before (withWindow (need G P) σ) (need G (add P (site σ))) := by
  intro K _ M e
  refine ⟨e.1.1,e.1.2,?_⟩
  unfold site
  rw [←normal_window]
  exact Tiny.good e.2 (Live.window e.1.1.active σ)

theorem rules (f : Gear d m k) (G : Roads m) : Rules G (game f G) := by
  constructor
  · intro i n l P Q hk hb hp
    exact Solves.reduce hk (bill_mono f i hb) (fun e => ⟨e.1,hp e.2⟩)
  · intro i n P hk
    exact Solves.infer hk (fun e => ⟨e.1,e.2,e.1.live⟩)
  · intro i n P p hk
    refine Solves.pay (ask (A := need G P) p (w := bill f i n) ?_) ?_
    · exact fun v => Solves.infer (hk v) (fun e => ⟨e.1.1,e.1.2,e.2⟩)
    rw [bill_add,one_mul]
    exact Nat.add_le_add_right (ask_le k) _
  · intro i n P σ hk
    refine Solves.pay (check (A := need G P) σ (w := bill f i n) ?_) ?_
    · exact Solves.infer hk (good_window G σ P)
    rw [bill_add,one_mul]
    exact Nat.add_le_add_right (test_le k) _
  · intro i n P hk
    refine Solves.pay (densePass (A := need G P) (w := bill f i n) ?_) ?_
    · exact Solves.infer hk (fun e => ⟨e.1.1,e.1.2,Shield.dense e.1.1 e.2⟩)
    rw [bill_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (test_le k)) _
  · intro i n P Q σ S hi hs he hk
    exact (flight (σ := σ) (P := P) (Q := Q) (f := f) hi hs (fun e g b => he e g b) hk).pay (flight_budget hi hs n)
  intro i n P x y r he
  exact conclude x y r he

theorem strategy (f : Gear d m k) (G : Roads m) (x₀ : Fin m) :
    Solves f 0 (bill f 0 (capacity m)) (need G (start m)) :=
  (rules f G).strategy x₀

end Rank2.Expose.Device

