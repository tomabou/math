import Rank2.OnlineCache.Adjust

/-! Refresh both primary tables using the same kernel. The secondary
column of every request is the geometric normalization representative. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
namespace Rank2.OnlineCache
open Online Forest
open Meso Meso.Delay Internal
variable {m p n a s d b k t c h w H : ℕ} {I J T : Type} {A B : Wire}
    {Y Z : Memory m p}

open Meso.Cache Forest.Stripe Run Code Transfer Polynomial Forest.Cup
variable [Fintype I] [Fintype T]

noncomputable def primary (d s : ℕ) (r : OnlineRect.Kernel)
    (q : Handler m n p a) (Y Z : Memory m p) (e : I → Line m) (f : T → Line m) :
    Cup.Reset m n p a s Y Z e f :=
  let l := adjust (Cup.main Y e) (Cup.main Z f) e (rep Y ∘ e) f (rep Z ∘ f)
    r d (Update.west m n p s) (fun t => q.left t Subtype.val)
  let k := adjust (Cup.main Y e) (Cup.main Z f) e (rep Y ∘ e) f (rep Z ∘ f)
    r d (Update.middle m n p s) (fun t => q.core t Subtype.val)
  .pair
    (.seq (.pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst)))) l)
    (.seq (.pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .snd)))) k)

theorem primary_ok (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 4*b) (ht : Fintype.card T ≤ 4*b)
    {r : OnlineRect.Kernel} (hq : OnlineRect.Inner r (reach m) (8*b) (8*d) w H)
    (q : Handler m n p a) (Y Z : Memory m p) (e : I → Line m) (f : T → Line m) :
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P Q : ℕ[X]),
      Fresh q g h A F L C R S σ x y c b d w H D ε P Q →
      Meets ((primary d s r q Y Z e f).run (height g) (A,F,pack Y e L C))
        (pack Z f (moveL C S L) (advance C S)) (pay c d w s (main Z f \ main Y e).card)
        (Q.eval (h+H+m)) := by
  have he : (main Y e).card ≤ 8*b := (main_size Y e).trans (by omega)
  have hf : (main Z f).card ≤ 8*b := (main_size Z f).trans (by omega)
  let B := State m n p a s (Cup.Pair n Y e)
  let π : Code B (Cache.Job m n p a s (Fin n) (main Y e)) :=
    .pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .fst)))
  let ρ : Code B (Cache.Job m n p a s (Line m) (main Y e)) :=
    .pair .fst (.pair (.seq .snd .fst) (.seq .snd (.seq .snd .snd)))
  intro K _ _ g h A F L C R S σ x y c D ε P Q hv
  have ha := adjust_ok hr (roomLeft hr.west) (roomLine m)
    e (rep Y ∘ e) f (rep Z ∘ f) (by omega) (by omega) he hf hs hq
    (Update.west m n p s) (fun t => q.left t Subtype.val)
    g h A F L _ c P Q hv.rates hv.factors (Update.west_ok hv.factors hv.applied)
    hv.old.left (hv.serves.left _ _ (Cache.remainder hr hf _))
  have hb := adjust_ok hr (roomLine m) (roomLine m)
    e (rep Y ∘ e) f (rep Z ∘ f) (by omega) (by omega) he hf hs hq
    (Update.middle m n p s) (fun t => q.core t Subtype.val)
    g h A F C _ c P Q hv.rates hv.factors (Update.middle_ok hv.factors hv.applied)
    hv.old.core (hv.serves.core _ _ (Cache.remainder hr hf _))
  unfold Cache.DeliversRefresh at ha hb
  have hu : Meets (π.run (height g) (A,F,pack Y e L C))
      (A,F,L.submatrix id Subtype.val) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have ht : Meets (ρ.run (height g) (A,F,pack Y e L C))
      (A,F,C.submatrix id Subtype.val) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  exact (pair_meets (seq_meets hu ha) (seq_meets ht hb)).weaken (by unfold pay;omega) (by omega)

end Rank2.OnlineCache
