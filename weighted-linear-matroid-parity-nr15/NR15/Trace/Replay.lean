import NR15.Trace.Measure

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Trace
open NR53 NR53.Phys NR53.Phys.Bands Finset Matrix Skew Skew.Hubs Front Wedge Classical
open Packing PlateUse Level
variable {F : Type} [Field F] [DecidableEq F] {n : ℕ} {γ : Fin n → Bool}
  {p s : Fin n → ℤ} {h : Fin n → Pile F} {j i k : Fin n}
  {a b root mate : Fin n → Fin n}
  {A B : Matrix (Fin n) (Fin n) F} {y : Fin n → F}
  {u : Fin n → Fin n → F} {d : Plate F n} {P : FamilyOut F (Fin n)} {t : ℕ}
  {E V : Type} [Fintype E] [Fintype V] [DecidableEq V]
  {T : Board F (Fin n) E V} {D : Trail V} {g : E → Key n}
  {X : Cabinet F} {σ : Fin n → ℕ}

theorem sound (r : Frame γ root s p h a j d P t T D g) :
    ∃ w M, (placed T a j d).Sound D s w root a (earlier a j d p) M := by
  obtain ⟨w,M,v⟩ := r.ok
  have o := opening r.fixed r.branch
  have H := v.coarsen (b:=a) (fun i k t => (o.parent _).symm.trans
    ((congrArg a t).trans (o.parent k)))
  exact ⟨_,_,H.localize r.branch.charged (Branch.inside (a:=a) (j:=j) (d:=d))⟩

theorem pivot_zero (r : Frame γ root s p h a j d P t T D g) :
    PlateUse.scalar a j d j = 0 := by
  simp [PlateUse.scalar,replacePart,r.branch.fixed,r.branch.info.pinned]

theorem inside (r : Frame γ root s p h a j d P t T D g) :
    ∀ i, PlateUse.scalar a j d i ≠ 0 → a i = a j := by
  intro i h
  rw [r.branch.fixed]
  by_contra b
  simp [PlateUse.scalar,replacePart,b] at h

theorem reused_wide {e : E} (r : Frame γ root s p h a j d P t T D g)
    (eq : g e = token γ a j) : IndexStack.wide j (fiber a j) :=
  previous_wide (opening r.fixed r.branch) r.ord r.old e (by rw [r.old.anchor,eq];rfl)

/-! Two scalar updates per tiny level. Each coordinate may use its own
stopping index. Reading the partner in the recurrence is valid because
throughout this interval the fiber has just these two axes. -/
def applyCov (X : Cabinet F) (mate : Fin n → Fin n) (y : Fin n → F) : ℕ → Fin n → F :=
  scan y (fun k z i => z i - z (mate i) * scalarAt X i.val k)

def replay (X : Cabinet F) (mate : Fin n → Fin n) (σ : Fin n → ℕ) (y : Fin n → F) :=
  fun i => applyCov X mate y (countAt X σ i) i

theorem update (v : Level.Sound n X) (q : Slice X σ h a)
    (r : Frame γ root s p h a j d P t T D g)
    (w : ¬IndexStack.wide j (fiber a j)) (e : a i = j)
    (m : Mates root mate) (l : Together X root) :
    countAt X (raised σ a j) i = countAt X (raised σ a j) (mate i) := by
  obtain ⟨_,_,z⟩ := sound r
  have u := z.cover _ _ (m.fixed i)
  have b := (one_step v q r w e).2.1
  have c := (one_step v q r w (u.trans e)).2.1
  rw [b,c,l _ _ (m.fixed i),q.uniform _ _ u]

theorem advance (v : Level.Sound n X) (q : Slice X σ h a)
    (r : Frame γ root s p h a j d P t T D g)
    (w : ¬IndexStack.wide j (fiber a j)) (m : Mates root mate)
    (l : Together X root) (y : Fin n → F) :
    dual j (PlateUse.scalar a j d) (replay X mate (raised σ a j) y) = replay X mate σ y := by
  funext i
  rw [dual_at]
  by_cases e : a i = j
  · obtain ⟨u,_,b⟩ := one_step v q r w e
    unfold replay
    rw [u]
    change _ = applyCov _ _ _ _ i - applyCov _ _ _ _ (mate i) *
      scalarAt X i.val (countAt X (raised σ a j) i)
    rw [b]
    by_cases eq : i = j
    · subst i
      rw [pivot_zero r,mul_zero,mul_zero]
    obtain ⟨_,_,z⟩ := sound r
    have t : a (mate i) = j := (z.cover _ _ (m.fixed i)).trans e
    have a₀ : mate i = j := by
      by_contra t'
      exact w ⟨mate i,i,t,e,t',eq,m.paired i⟩
    rw [update v q r w e m l,a₀]
  have b : countAt X (raised σ a j) i = countAt X σ i := by simp [countAt,raised,e]
  simp [PlateUse.scalar,replacePart,e,replay,b]

end NR15.Trace
