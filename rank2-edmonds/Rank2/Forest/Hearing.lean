import Rank2.Forest.AnswerBatch

/-! The combined charged line-screen program. Both stages operate on
the same registers. Only the second stage needs a joint strip. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Draft
open Internal Circuit Run
open scoped Classical

variable {m p w h : ℕ} {K I : Type} [Field K] [Fintype I] [DecidableEq K]
    {A : Wire} {g : Gauge K} {x : A K} {Y : Memory m p} {J : Journal Y}
    {P : Draft J} {H : Shape J}
    {C : Mid m K} {R : EntryTable m p K} {v z u : Probe p K}
    {r : Bank A (Line m) I} {e : I → Fin p}
    {q : Reader A (Key m (Channel p) Unit)} {a : Fin m → K}
    {t : Depot A m (Channel p) Unit} {pay : ℕ → ℕ}

def hear (H : Shape J) (q : Reader A (Key m (Channel p) Unit))
    (e : I → Fin p) (r : Bank A (Line m) I) (f : Families A H.draft)
    (t : Depot A m (Channel p) Unit) : Select A H.draft.Report :=
  (review H q e r f).bind fun F =>
    (finish t F).bind fun d => .label (judged F d)

def Charged (m p n w : ℕ) (pay : ℕ → ℕ) (d t : ℕ) :=
  ∃ s, s ≤ 8*d ∧ s ≤ m ∧ t ≤ m*Challenge.bill n w + pay s + 4*d*(p*23)

theorem heard {f : Families A H.draft}
    (hh : Ready H C R v) (hq : Supplies g q x (Board.place C R v z).read w h)
    (hr : Delivers g r x (R.submatrix id e) 4 h) (hf : Suitable H.draft g h f x R e)
    (ht : Delayed g t x (Board.place C R u z) a w h pay) :
    Flows g (hear H q e r f t) x (fun d y l =>
      H.draft.Screened C R v d ∧ y = x ∧
      Charged m p (Fintype.card I) w pay (drop Y (contract d H.a)) l) (peak h) := by
  unfold hear
  refine Flows.bind_same (reviewed hh hq hr hf) ?_
  rintro F _ l ⟨⟨he,rfl⟩,hl⟩
  have hm := (finished ht he).weaken le_rfl (show 4*h+7 ≤ peak h by unfold peak; omega)
  refine Flows.bind_same hm ?_
  rintro d _ l' ⟨⟨hd,rfl⟩,hl'⟩
  have hd' := he.failures_count hd H.a
  refine Flows.label ⟨he.complete hd,rfl,count (scope F),?_,Charge.count_le _,?_⟩
  · have := scope_le F
    omega
  · have := Nat.mul_le_mul_right (p*23) hd'
    omega

end Rank2.Forest.Draft
