import Rank2.OnlineCache.Adjust

/-! The two splices of the terminal pivots. The second request
reuses the current panel directly, without another correction. -/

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

noncomputable def terminal (d s : ℕ) (r : OnlineRect.Kernel)
    (q : Handler m n p a) (e : I → Fin p) (f : T → Fin p) :
    Code (Cup.State m n p a s (Cup.Terminal m e)) (Cup.Terminal m f) :=
  adjust (Cup.cols e) (Cup.cols f) e e f f r d (Update.east m n p s)
    (fun t => q.right t Subtype.val)

theorem terminal_ok (hr : Room m n p b d w H) (hs : s ≤ m)
    (hi : Fintype.card I ≤ 8*b) (ht : Fintype.card T ≤ 8*b)
    {r : OnlineRect.Kernel} (hq : OnlineRect.Inner r (reach m) (8*b) (8*d) w H)
    (q : Handler m n p a) (e : I → Fin p) (f : T → Fin p) :
    ∀ (K : Type) [Field K] [DecidableEq K] (g : Gauge K) (h : ℕ)
      (A : Held m n p a K) (F : Change m n p s K)
      (L : Matrix (Fin n) (Line m) K) (C : Mid m K) (R : EntryTable m p K)
      (S : Mid m K) (σ : Fin s ↪ Fin m) (x y : Fin m → K)
      (c : ℕ) (D ε : ℝ) (P Q : ℕ[X]),
      Fresh q g h A F L C R S σ x y c b d w H D ε P Q →
      Meets ((terminal d s r q e f).run (height g) (A,F,packRight e R))
        (packRight f (moveR C S R)) (pay c d w s (cols f \ cols e).card)
        (Q.eval (h+H+m)) := by
  intro K _ _ g h A F L C R S σ x y c D ε P Q hv
  have hf := (Cup.size f).trans ht
  have hz := adjust_ok hr (roomLine m) (roomLeft hr.east) e e f f hi ht
    ((Cup.size e).trans hi) hf hs hq (Update.east m n p s) (fun t => q.right t Subtype.val)
    g h A F R _ c P Q hv.rates hv.factors (Update.east_ok hv.factors hv.applied)
    hv.old.right (hv.serves.right _ _ (Cache.remainder hr hf _))
  exact hz.weaken (by unfold pay;omega) le_rfl

noncomputable def append (q : Handler m n p a) (e : I → Fin p) (f : T → Fin p) :
    Code (Both (Held m n p a) (Terminal m e)) (Terminal m f) :=
  prefetch e e f f (delivered (f:=cols f) (e:=cols e)
    .snd (.seq .fst (q.right (cols f \ cols e : Finset (Fin p)) Subtype.val)))

variable {K : Type} [Field K] [DecidableEq K]
    {L : Matrix (Fin n) (Line m) K} {C : Mid m K} {R : EntryTable m p K}
    {q : Handler m n p a} {g : Gauge K} {A : Held m n p a K}
    {P : ℕ[X]} {D ε : ℝ} {e : I → Fin p} {r : T → Fin p} {h' : ℕ}

theorem append_ok (hr : Room m n p b d w H) (hi : Fintype.card I ≤ 8*b)
    (ht : Fintype.card T ≤ 8*b)
    (hs : Serves q g h h' c b d w D ε P H A L C R) :
    Meets ((append q e r).run (height g) (A,packRight e R))
      (packRight r R) (pay c d w 0 (cols r \ cols e).card) (max h h') := by
  have hf := (Cup.size r).trans ht
  have hu := hs.right (cols r \ cols e : Finset (Fin p)) Subtype.val
    (Cache.remainder hr hf (cols e))
  rw [Fintype.card_coe] at hu
  have ha : Meets ((Code.fst (A := Held m n p a) (B := Terminal m e)).run
      (height g) (A,packRight e R)) A 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hb : Meets ((Code.snd (A := Held m n p a) (B := Terminal m e)).run
      (height g) (A,packRight e R)) (packRight e R) 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have hh := Cache.price hr (roomLine m) hf c 0 (cols r \ cols e).card
  have hj := (roomLeft hr.east).trans hr.mul.large
  have hw := delivered_ok (N:=R) (e:=cols e) (f:=cols r) e e r r (hi.trans hr.mul.middle)
    (ht.trans hr.mul.middle) hj _ hb (seq_meets ha hu)
  exact hw.weaken (by unfold pay;omega) (by omega)

end Rank2.OnlineCache
