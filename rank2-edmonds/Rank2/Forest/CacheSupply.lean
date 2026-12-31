import Rank2.Forest.CacheView
import Rank2.Meso.Owner

/-! Simultaneous updates of the two primary cache tables and the
first update of the right cache. New pivots are charged once. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Cup
open Code Run Internal Polynomial Transfer Meso Meso.Delay Stripe
open scoped Classical

variable {I T K : Type} [Fintype I] [Fintype T]
    {m n p s a b c d w H h : ℕ} [Field K] [DecidableEq K]
    {Y Z : Memory m p} {L : Matrix (Fin n) (Line m) K}
    {C S : Mid m K} {R : EntryTable m p K} {q : Handler m n p a}
    {x y : Fin m → K} {σ : Fin s ↪ Fin m}
    {g : Gauge K} {A : Held m n p a K} {F : Change m n p s K}
    {P Q : ℕ[X]} {D ε : ℝ}

structure Fresh (q : Handler m n p a) (g : Gauge K) (h : ℕ)
    (A : Held m n p a K) (F : Change m n p s K)
    (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
    (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
    (c b d w H : ℕ) (D ε : ℝ) (P Q : ℕ[X]) : Prop where
  rates : Cache.Rates P Q
  factors : Low g h (Change m n p s) F
  applied : Applied L C R S σ x y F
  old : Dense g h L C R
  new : Dense g h (moveL C S L) (advance C S) (moveR C S R)
  serves : Serves q g h (P.eval (h+H+m)) c b d w D ε P H A
    (moveL C S L) (advance C S) (moveR C S R)

abbrev State (m n p a s : ℕ) (B : Wire) :=
  Both (Held m n p a) (Both (Change m n p s) B)

abbrev Reset (m n p a s : ℕ) (Y Z : Memory m p) (e : I → Line m) (r : T → Line m) :=
  Code (State m n p a s (Pair n Y e)) (Pair n Z r)

def pay (c d w s t : ℕ) := 2*Cache.refreshW c d w s t

theorem pay_mono {t u : ℕ} (ht : t ≤ u) : pay c d w s t ≤ pay c d w s u := by
  unfold pay Cache.refreshW steps
  gcongr

theorem main_reset (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 4*b) (ht : Fintype.card T ≤ 4*b)
    (q : Handler m n p a) (Y Z : Memory m p) (e : I → Line m) (r : T → Line m) :
    ∃ z : Reset m n p a s Y Z e r,
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P Q : ℕ[X]),
      Fresh q g h A F L C R S σ x y c b d w H D ε P Q →
      Meets (z.run (height g) (A,F,pack Y e L C))
        (pack Z r (moveL C S L) (advance C S)) (pay c d w s (main Z r \ main Y e).card)
        (Q.eval (h+H+m)) := by
  have he : (main Y e).card ≤ 8*b := (main_size Y e).trans (by omega)
  have hf : (main Z r).card ≤ 8*b := (main_size Z r).trans (by omega)
  have h₀ : (Cache.columns Y e).showAll.For (main Y e) w := Cache.marks_ok hr hi Y e
  have h₁ : (Cache.columns Z r).showAll.For (main Z r) w := Cache.marks_ok hr ht Z r
  obtain ⟨l,hl⟩ := Cache.left hr hs he hf h₀ h₁ q
  obtain ⟨k,hk⟩ := Cache.core hr hs he hf h₀ h₁ q
  let B := State m n p a s (Pair n Y e)
  let π : Code B (Cache.Job m n p a s (Fin n) (main Y e)) :=
    .pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst)))
  let ρ : Code B (Cache.Job m n p a s (Line m) (main Y e)) :=
    .pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .snd)))
  refine ⟨.pair (.seq π l) (.seq ρ k),?_⟩
  intro K _ _ g h A F L C R S σ x y c D ε P Q hv
  have ha := hl K g h A F L C R S σ x y c D ε P Q hv.rates hv.factors hv.applied
    hv.old hv.new hv.serves
  have hb := hk K g h A F L C R S σ x y c D ε P Q hv.rates hv.factors hv.applied
    hv.old hv.new hv.serves
  unfold Cache.DeliversRefresh at ha hb
  have hu : Meets (π.run (height g) (A,F,pack Y e L C))
      (A,F,L.submatrix id Subtype.val) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets (ρ.run (height g) (A,F,pack Y e L C))
      (A,F,C.submatrix id Subtype.val) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets (seq_meets hu ha) (seq_meets ht hb)).weaken (by unfold pay;omega) (by omega)

theorem right_reset (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 8*b) (ht : Fintype.card T ≤ 8*b)
    (q : Handler m n p a) (e : I → Fin p) (r : T → Fin p) :
    ∃ z : Code (State m n p a s (Terminal m e)) (Terminal m r),
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P Q : ℕ[X]),
      Fresh q g h A F L C R S σ x y c b d w H D ε P Q →
      Meets (z.run (height g) (A,F,packRight e R))
        (packRight r (moveR C S R)) (pay c d w s (cols r \ cols e).card)
        (Q.eval (h+H+m)) := by
  have hj := (roomLeft hr.east).trans hr.mul.large
  have h₀ : (Cache.Locations.direct e).showAll.For (cols e) w :=
    Cache.Locations.direct_ok e (hi.trans hr.mul.middle) hj
  have h₁ : (Cache.Locations.direct r).showAll.For (cols r) w :=
    Cache.Locations.direct_ok r (ht.trans hr.mul.middle) hj
  obtain ⟨z,hz⟩ := Cache.right hr hs ((size e).trans hi) ((size r).trans ht) h₀ h₁ q
  refine ⟨z,?_⟩
  intro K _ _ g h A F L C R S σ x y c D ε P Q hv
  exact (hz K g h A F L C R S σ x y c D ε P Q hv.rates hv.factors hv.applied
    hv.old hv.new hv.serves).weaken (by unfold pay;omega) le_rfl

end Rank2.Forest.Cup
