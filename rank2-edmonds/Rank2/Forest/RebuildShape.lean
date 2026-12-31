import Rank2.Forest.RebuildWake

/-! The complete pre-screening pass, including recovery of the
actual columns for all exterior records, activation, and joining. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Rebuild
open Fast Run Polynomial Circuit Internal Code
open scoped Classical

variable {m p d w h c t : ℕ} {I K : Type} [Fintype I] [Field K] [DecidableEq K]
    {A : Wire} {g : Gauge K} {x : A K} {T : Task A d m p}
    {C : Mid m K} {R : EntryTable m p K} {v v₀ : Probe p K}
    {a : Fin m → K} {z : Fin d → K} {pay : ℕ → ℕ}
    {G : Kit d m} {P Q : ℕ[X]} {Y : Memory m p} {J : Journal Y}
    {E : Support m} {s : Pointers E p} {e : I → Fin p} {r : Bank A (Line m) I}

def shape (G : Kit d m) (J : Journal Y) (T : Task A d m p) (s : Pointers E p)
    (e : I → Fin p) (r : Bank A (Line m) I) :
    Flow A (fun _ : Draft.Shape J => Expansion.Columns m p) :=
  if h : J.Proper then
    (StripTest.recover T.depot J.test).bind fun f =>
      (wake G Y T s e r).retain.bind fun L =>
        (Draft.outline J L (J.post h f) ((T.pull .fst).switch .snd)).bind fun H =>
          .send H .snd
  else .fail

structure Shaped (g : Gauge K) (c : ℕ) (C : Mid m K) (R : EntryTable m p K)
    (H : Draft.Shape J) (t : Expansion.Columns m p K) : Prop where
  ready : Draft.Ready H C R t.1
  loyal : H.draft.Loyal
  column : Current g c R t.1 t
  probe : Small g ((count H.draft.D+1)*(2*c+7)) (Matrix.of t.1)

def shapeW (J : Journal Y) (n w t : ℕ) (pay : ℕ → ℕ) :=
  (pay (count (StripTest.region J.test)) + Fintype.card J.outer * StripTest.cost p 4) +
    (wakeW m p n w t + Draft.shapeW m w)

def shapeH (P Q : ℕ[X]) (m n c h : ℕ) :=
  max (StripTest.testH h) (max (Expansion.peak P Q m n c h) (Draft.peak h))

theorem shaped (hg : Valid G t P Q) (ht : Open T g x c w h pay z a C R v v₀)
    (hy : Y.Compatible C R v) (hv : Small g (Y.allowance c) v)
    (hj : J.Valid C R v v₀) (he : Function.Injective e) (hp : Panel E R (map e))
    (hs : s.Valid R) (hi : Inside E Y.forest.active)
    (hr : Delivers g r x (R.submatrix id e) 4 h) :
    Arrives g (shape G J T s e r) x (Shaped g c C R)
      (shapeW J (Fintype.card I) w t pay) (shapeH P Q m (Fintype.card I) c h) := by
  have hc := StripTest.recovered (e := J.test) ht.depot ht.peak
    (fun i => (hj.outside i).2.2.2)
  rw [shape,dite_eq_left hj.proper]
  unfold shapeW shapeH
  refine Arrives.bind hc ?_
  rintro f x₁ ⟨hf,hx₁⟩
  subst x₁
  refine (woke hg ht hy hv he hp hs hi hr).retain.bind ?_
  rintro L ⟨x',y⟩ ⟨hx,hu⟩
  change x' = x at hx
  subst x'
  have h₁ : Meets ((Code.fst (A := A) (B := Expansion.Columns m p)).run
      (height g) (x,y)) x 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd (A := A) (B := Expansion.Columns m p)).run
      (height g) (x,y)) y 0 0 := ⟨rfl,le_rfl,le_rfl⟩
  have h₃ := (ht.pull h₁).switched h₂ (updated hu)
  have hl := Draft.shaped h₃ (hj.post_sound hy hf) hj (J.posted hj.proper f)
    hu.extendsOld hu.correct hu.live
  refine Arrives.bind_right (v := 0) (b := 0) hl (Nat.le_of_eq (add_zero _))
    (max_eq_left (Nat.zero_le _)).le ?_
  rintro H x₂ ⟨⟨hd,h₄,hv'⟩,hx₂⟩
  subst x₂
  exact Arrives.send h₂ ⟨hd,h₄,updated hu,hv'⟩

end Rank2.Forest.Rebuild
