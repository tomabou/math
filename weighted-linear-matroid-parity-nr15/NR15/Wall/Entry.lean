import NR15.Parity.Read
import NR15.Parity.Fiber
import NR15.Bridge.Event
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Wall

open NR53 NR53.Wedge NR53.Wedge.Spin NR53.Branched NR53.Skew
open NR53.Repair NR53.Repair.Actual NR53.Repair.Actual.Middle NR53.Phys
open NR53.Wedge.Spin.Crop
open scoped Classical
variable {F : Type} [Field F] [DecidableEq F] {n m d : ℕ}
  {g a : Fin n → Fin n} {π p q : Fin n → ℤ} {i j : Fin n}
  {K C D G : Matrix (Fin n) (Fin n) F} {A H : Form F (Fin n → F)}
  {φ : (Fin n → F) →ₗ[F] (Fin m → F)}
  {Z₀ : List (Fin m)} {p₀ : Fin m → ℤ} {H₀ : Form F (Fin m → F)}
  {r : Middle.Layer F n}


theorem pushed (s : Internal g D) :
    transport D (outside g K) = outside g (transport D K) := by
  ext i j
  by_cases e : g i = g j
  · rw [show outside g (transport D K) i j = 0 from ite_eq_left e]
    by_contra h
    obtain ⟨k,l,u,v,w⟩ := transport_trace h
    exact w (ite_eq_left ((s i k u).symm.trans (e.trans (s j l v))))
  rw [show outside g (transport D K) i j = transport D K i j from ite_eq_right e]
  apply sub_eq_zero.mp
  by_contra h
  have t : transport D (outside g K - K) i j ≠ 0 := by
    rw [Repair.transport,Matrix.mul_sub,Matrix.sub_mul];exact h
  obtain ⟨k,l,u,v,w⟩ := transport_trace t
  have m : g k ≠ g l := fun z => e ((s i k u).trans (z.trans (s j l v).symm))
  exact w (sub_eq_zero.mpr (ite_eq_right m))

theorem step_map (s : Internal g D) (h : Repair.Carries p q D) :
    Parity.LocalMap g q p (colsMap D) := by
  intro i j e
  have e : D i j ≠ 0 := (congrFun (colsMap_axis D i) j) ▸ e
  exact ⟨(s _ _ e).symm,h _ _ e⟩

theorem outside_pull (h : Spin.physical H = outside g K)
    (s : Internal g D) :
    Spin.physical (H.pull (colsMap D)) = outside g (transport D K) := by
  rw [Spin.Deferred.Ledger.pull_columns,h,pushed s]

theorem part (h : Spin.physical H = outside g K) (s : Internal g D)
    (same : ∀ i j, g i ≠ g j → A.val (axis F i) (axis F j) = transport D K i j)
    (cost : ∀ i j, g i = g j → A.val (axis F i) (axis F j) ≠ 0 → 0 ≤ q i + q j) :
    Parity.LocalForm g q (Parity.extra A (H.pull (colsMap D))) := by
  intro i j w
  change A.val (axis F i) (axis F j) - Spin.physical (H.pull (colsMap D)) i j ≠ 0 at w
  rw [outside_pull h s,outside,Matrix.of_apply] at w
  split at w
  · rename_i e
    exact ⟨e,cost i j e (by rwa [sub_zero] at w)⟩
  · rename_i e
    exact (w (sub_eq_zero.mpr (same i j e))).elim

theorem legal (h : Spin.physical H = outside g K) (u : Exterior g p K) :
    Legal p 0 H := by
  intro i j w
  change Spin.physical H i j ≠ 0 at w
  rw [h,outside,Matrix.of_apply] at w
  split at w
  · exact (w rfl).elim
  · rename_i e;exact ⟨u _ _ e w,by simp⟩

theorem carries (r : Middle.Layer F n) : Repair.Carries r.price r.price r.change := by
  intro i j h
  rcases Middle.Layer.cases h with rfl|⟨rfl,v⟩
  · exact le_rfl
  exact (r.allowed i v).2.1

theorem release (r : Middle.Layer F n)
    (a : Spin.physical H = outside r.top K)
    (b : Spin.physical A = outside r.child (transport r.change K))
    (v : SoundAt r.top r.price r.child (transport r.change K))
    (x : Parity.Respond H₀ Z₀ p₀ H φ r.old r.top) :
    Parity.Respond H₀ Z₀ p₀ A (φ.comp (colsMap r.change)) r.price r.child := by
  refine x.lower r.sub (step_map r.local_change (carries r))
    (part a r.local_change ?_ ?_) (fun _ m e => Parity.cost r m e)
  · intro i j c
    change Spin.physical A i j = _
    rw [b]
    exact ite_eq_right (fun e => c (r.sub _ _ e))
  intro i j e h
  change Spin.physical A i j ≠ 0 at h
  rw [b,outside,Matrix.of_apply] at h
  split at h
  · exact (h rfl).elim
  · rename_i u;exact v i j e u h


end NR15.Wall
