import Rank2.Forest.Reuse
import Rank2.Forest.SlotTurn

/-! Renew both the complementary frames and the cells selected by
these frames. In the batched regime neither is stored. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Curtain
open Internal Space Code Run Charge Polynomial
open scoped Classical

variable {m p h w k t : ℕ} {I T J K : Type} [Fintype I] [Fintype T] [Online.Address I] [Online.Address T] [Fintype J] [Online.Address J]
    [Field K] [DecidableEq K] [DecidableEq I] [DecidableEq T]
    {A : Wire} {Y Z : Memory m p} {e : I → Line m} {q : T → Line m}
    {g : Gauge K} {x : A K} {C D : Mid m K} {b d : Right m K}
    {U : Matrix I (Line m) K} {V : Matrix (I ⊕ T) (Line m) K}
    {s : Curtain Y e} {B : Bool} {v : Code A s.wire} {u : s.wire K}
    {L : Matrix (Line m) J K} {R : Matrix J (Line m) K}
    {a : Bank A (Line m) J} {c : Bank A J (Line m)} {f : Bank A (Line m) (Line m)}
    {y : Bank A I (Line m)} {z : Bank A (I ⊕ T) (Line m)}
    {r : Renovate Y Z e q} {S : Finset Y.nodes} {P : ℕ[X]}

def renew (B : Bool) (s : Curtain Y e) (v : Code A s.wire) (r : Renovate Y Z e q)
    (y : Bank A I (Line m)) (z : Bank A (I ⊕ T) (Line m))
    (a : Bank A (Line m) J) (c : Bank A J (Line m)) (f : Bank A (Line m) (Line m)) :
    Flow A (fun l : Curtain Z (Sum.elim e q) => l.wire) :=
  if B then
    .after (reserve A m (I ⊕ T)) <|
      (r.applyAll (s.frames v) y z).retain.bind fun l =>
        .send (materialize l) (.pair .snd (.seq .fst (Canvas.revise
          (s.frames v) (Renovate.load l) (s.view v) a c f)))
  else
    .send (plain _ _) (.pair (.flag false) (.flag false))

def expense (B : Bool) (m n l o w k j : ℕ) :=
  if B then
    70*m*levels m + (2*m*n + (Renovate.fee m n (2*(l+2*o)) +
      (ColumnSheet.price m n + (ColumnSheet.price m n +
        Canvas.updatedCost m n o (2*(3*(2*(l+2*o)))+k) w j))))
  else 2

def peak (P : ℕ[X]) (m l o j h t : ℕ) :=
  let H := Renovate.limit m h
  max (Renovate.ceiling P m (2*(l+2*o)) H) (Canvas.cellPeak j (max t H))

theorem renewed (hp : Renovate.Peak P)
    (hs : Holds B s g u U C h) (hv : Meets (v.run (height g) x) u 0 0)
    (he : Function.Injective e) (hh : 2 ≤ h) (hi : Fintype.card (I ⊕ T) ≤ 2*m)
    (hy : Delivers g y x U 4 h) (hz : Delivers g z x V 4 h)
    (hm : V.submatrix Sum.inl id = U - U.submatrix id q * V.submatrix Sum.inr id)
    (hb : Bond r.home S C D b d) (hy' : Y.Canonical b) (hz' : Z.Canonical d)
    (hd : Live Z.forest.active d)
    (ha : Delivers g a x L 4 h) (hc : Delivers g c x R 4 h)
    (hf : Delivers g f x D w t) (hD : D = C+L*R) (hD' : Small g h D) :
    Arrives g (renew B s v r y z a c f) x (fun l t => Holds B l g t V D h)
      (expense B m (Fintype.card (I ⊕ T)) (Fintype.card T) (added Y Z + number (rise Y Z))
        w (novel r.home S).card (Fintype.card J))
      (peak P m (Fintype.card T) (added Y Z + number (rise Y Z)) (Fintype.card J) h t) := by
  unfold renew expense peak
  cases B
  · exact Arrives.send (y := (false,false)) ⟨rfl,le_rfl,Nat.zero_le _⟩
      (fun e => (Bool.false_ne_true e).elim)
  simp only [↓reduceIte]
  refine Arrives.weaken (Arrives.after (reserve_meets m (I ⊕ T)) ?_)
    (reserve_bound ..) (max_eq_right (Nat.zero_le _)).le
  obtain ⟨hl,hu⟩ := hs.access hv rfl
  have hh' := Renovate.raised m h
  have hx := (Renovate.all hp r he (hh.trans hh') hi hl
    (hy.weaken le_rfl hh') (hz.weaken le_rfl hh') hm).retain
  refine Arrives.bind hx ?_
  rintro j ⟨x',t'⟩ ⟨hx',ht⟩
  change x' = x at hx'
  subst x'
  obtain ⟨hj,hj'⟩ := Renovate.activated ht hz.small hh hi
  have hw := Canvas.widths hj' hb hy' hz' hd
  have hm' := hh'.trans (le_max_right t _)
  have hd' := Canvas.revised r hw (hu.mono (le_max_right t _))
    (ha.weaken le_rfl hm') (hc.weaken le_rfl hm')
    (hf.weaken le_rfl (le_max_left _ _)) hD
  have h₁ : Meets ((Code.fst (A := A) (B := j.wire)).run (height g) (x,t')) x 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  have h₂ : Meets ((Code.snd (A := A) (B := j.wire)).run (height g) (x,t')) t' 0 0 :=
    ⟨rfl,le_rfl,le_rfl⟩
  refine Arrives.send ((pair_meets h₂ (seq_meets h₁ hd')).weaken ?_ ?_)
    (materialized hj hD')
  · rw [zero_add,zero_add]; exact le_rfl
  · rw [max_eq_right (Nat.zero_le _),max_eq_right (Nat.zero_le _)]

end Rank2.Forest.Curtain
