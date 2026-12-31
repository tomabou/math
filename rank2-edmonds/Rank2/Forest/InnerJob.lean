import Rank2.Forest.InnerSeal

/-!
# A positive connected result as a job
The shifted compact tuple is already present. Constructing the
absolute position reads each original coordinate at most once.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Inner
open Internal Circuit Bundle Component Transfer Code Run

variable {m k p h t b : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {B : Support m} {U : Tree B} {σ : Fin k ↪ Fin m} {x : Fin m → K}
    {a : A K} {g : Gauge K} {y : Fin k → K} {X : Code A (Point m)}
    {Y : Code A (Point k)} {C : Mid m K} {R : EntryTable m p K} {v u : Probe p K}
    {e : Covers σ B} {z : Defect k} {c : Fin p}

def endpoint (e : Covers σ B) (X : Code A (Point m)) (Y : Code A (Point k)) :
    Code A (Point m) :=
  .tab fun i => if hi : B i then .add (.atIdx X i) (.atIdx Y (Component.locate e i hi))
    else .atIdx X i

theorem endpoint_ok (e : Covers σ B) (hx : Cost g X a x 0 t) (hy : Cost g Y a y 0 b) :
    Cost g (endpoint e X Y) a (x + Bundle.extend σ y) (m*7) (t+b+3) := by
  rw [show m*7 = Fintype.card (Fin m)*(5+2) by simp]
  refine Cost.table (w := 5) ?_
  intro i
  rw [Pi.add_apply]
  split
  · next hi =>
    have hr : Bundle.extend σ y i = y (Component.locate e i hi) := by
      simpa only [Component.locate_eq] using Palette.extend_site σ y (Component.locate e i hi)
    rw [hr]
    exact (hx.get i).add (hy.get _)
  · next hi =>
    have he : B i = false := Bool.eq_false_iff.mpr hi
    rw [e.on y i he,add_zero]
    exact (hx.get i).weaken (by decide) (by omega)

def Defect.job (z : Defect k) (U : Tree B) (e : Covers σ B) (c : Fin p)
    (X : Code A (Point m)) (Y : Code A (Point k)) : Job A m (Channel p) Unit :=
  ⟨B,(z.seal U e c).guards .inl,endpoint e X Y⟩

theorem job_ok (v u : Probe p K)
    (hv : Result (subTree U e) (subB σ C) (subR σ (actual R c)) z y)
    (hx : Cost g X a x 0 t) (hy : Cost g Y a y 0 b) (hh : t+b+3 ≤ h) :
    Job.Proposal g h a (Board.place C R v u) x (z.job U e c X Y) := by
  have he := endpoint_ok e hx hy
  obtain ⟨S,hS,hg⟩ := lifted hv v u
  refine ⟨_,he.run.weaken (by omega) (by omega),fun i => (he.low i).trans hh,?_,
    Board.place (advance C S) (moveR C S R) v u,?_,hg⟩
  · intro i hi
    rw [Pi.add_apply,e.on y _ hi,add_zero]
  · refine ⟨S,?_,Board.shifted ..⟩
    rw [add_sub_cancel_left]
    exact hS

theorem job_bound (z : Defect k) (U : Tree B) (e : Covers σ B) (c : Fin p)
    (X : Code A (Point m)) (Y : Code A (Point k)) :
    1+count (z.job U e c X Y).sites + Circuit.weight (z.job U e c X Y).rules ≤
      24236*count B := by
  unfold Defect.job
  simp only
  have hh := Seal.guards_weight (ρ := _root_.Sum.inl (β := Bool)) (T := Unit) (z.seal U e c)
  have := Seal.pos U.mem
  omega

end Rank2.Forest.Inner
