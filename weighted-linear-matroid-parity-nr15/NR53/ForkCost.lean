import NR53.BudCost
import NR53.ArmBudget

/-! A joint test selects exactly one of insertion and reuse. The
column-dependent bound applies only when a new bud is needed. -/
set_option autoImplicit false
namespace NR53.Ordinary.HI
variable {F : Type} [Field F] [DecidableEq F]
variable {I : Type*} {X : Type} {T U : I → ℝ}
variable {u : I → Frame F} {x y z : I → ℕ} {a : I → X}

def changes (u : Frame F) (q : Arms) : Edit F :=
  if q.1 = q.2.1 then addBud u q.1 (q.2.2.1.2 0) (q.2.2.2.1.2 0) q.2.2.2.2
  else (chart u,bindOld (index u) q)

theorem paid_changes (u : I → Frame F) (q : I → Arms) (h : Budget T)
    (pos : ∀ t, 1 ≤ limit (u t))
    (link : ∀ t, (((q t).2.2.2.2.1:ℝ)+2)*limit (u t) ≤ T t)
    (size : ∀ t, (q t).1 = (q t).2.1 → ((scans (u t) (q t).1:ℝ)+1)*limit (u t) ≤ T t) :
    Paid F (fun t => (u t,q t)) (fun t => changes (u t) (q t)) T := by
  have raw := Fixed.var (F := F) (X := Frame F × Arms)
  have w := raw.snd
  apply Paid.test (p := fun t => (q t).1 = (q t).2.1) h ((w.fst.eq w.snd.fst).paid _ h)
  · let J := {t : I // (q t).1 = (q t).2.1}
    let src := fun t : J => (u t,q t)
    have ht : Budget (fun t : J => T t) := fun t => h t
    have e := paid_addBud (raw.fst.paid src ht) (w.fst.paid src ht)
      ((w.snd.snd.fst.snd.get (.num 0)).paid src ht)
      ((w.snd.snd.snd.fst.snd.get (.num 0)).paid src ht)
      (w.snd.snd.snd.snd.paid src ht) ht (fun t => pos t) (fun t => link t)
      (fun t => size t t.property)
    exact e.congr (fun i => by rw [changes,ite_eq_left i.property])
  · let J := {t : I // ¬(q t).1 = (q t).2.1}
    let src := fun t : J => (u t,q t)
    have ht : Budget (fun t : J => T t) := fun t => h t
    have e := paid_bindOld ((fixed_index raw.fst).paid src ht) (w.paid src ht)
      ht (fun t => pos t) (fun t => by
        apply le_trans _ (link t)
        exact mul_le_mul_of_nonneg_right (by dsimp [src];linarith) (Nat.cast_nonneg _))
    exact ((raw.fst.snd.snd.fst.paid src ht).pair e).congr
      (fun t => by rw [changes,ite_eq_right t.property];rfl)

theorem paid_drawFork (u : I → Frame F) (x y : I → ℕ) (q : I → Arms) (h : Budget T)
    (pos : ∀ t, 1 ≤ limit (u t))
    (link : ∀ t, (((q t).2.2.2.2.1:ℝ)+2)*limit (u t) ≤ T t)
    (size : ∀ t, (q t).1 = (q t).2.1 → ((scans (u t) (q t).1:ℝ)+1)*limit (u t) ≤ T t)
    (fee : Budget U) (high : ∀ i, ((q i).2.2.1.1:ℝ) ≤ T i)
    (count : ∀ i, ((q i).2.2.2.2.1:ℝ) ≤ U i)
    (vol : ∀ i, ((q i).2.2.2.2.1:ℝ)*U i ≤ T i)
    (le : ∀ i, ((((shelves (u i)).2.2 (x i)).2.1+
      ((shelves (u i)).2.2 (y i)).2.1 : ℕ):ℝ) ≤ U i) :
    Paid F (fun t => (u t,x t,y t,q t)) (fun t => drawFork (u t) (x t) (y t) (q t)) T := by
  have raw := Paid.input (F := F) (T := T) (a := fun t => (u t,x t,y t,q t))
  have m := (raw.fst.pair raw.snd.snd.snd).seq (paid_changes u q h pos link size)
  have idx := raw.fst.thenFixed (fixed_index Fixed.var) h
  have w := (idx.pair (raw.fst.snd.snd.snd.snd.pair raw.snd)).seq
    (paid_distribute _ _ x y q h fee high count vol le)
  exact raw.fst.fst.pair (raw.fst.snd.fst.pair (m.fst.pair (m.snd.pair w)))

end NR53.Ordinary.HI
