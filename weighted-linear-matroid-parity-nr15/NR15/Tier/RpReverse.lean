import NR15.Tier.RoUnit
import NR53.TieLabMidAscentLoop

/-! A full ascent carries all old sources and preserves the unexposed prices. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair.Actual.Middle.Veil
open Matrix Finset Skew Skew.Hubs Front Wedge Phys Classical Branched.Rescan.Period
variable {F U H Y : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {E : A.Resolution}
  {q : Fin n → Y} {K D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} {t : U → F} {i j : Fin n} {k : H}
variable [DecidableEq F] {P₀ : H → FamilyOut F (Fin n)}
  {z z' : Cabinet F} {d P Q : Fin n → ℤ} {u α : ℤ}
  {J G : Matrix (Fin n) (Fin n) F} {root : Fin n → Fin n} {color : Fin n → Bool}
  {M N W : (Fin n → F) →ₗ[F] (Fin n → F)}
variable {h h' : Fin n → Pile F} {l : Fin n → Fin n} {s p f : Fin n → ℤ}
  {C : Matrix (Fin n) (Fin n) F} {L : Set (Fin n)} {y : Fin n → Fin n → F}
variable {a R T : ℕ} {v v' : Grid F}
variable {c : Fin n → Bool} {β : Fin n → F} {g : Fin n → Fin n} {b : Bool}

variable {r : Layer F n} {e : Segment} {y₀ : Atlas F} {ξ ξ' : ℕ → Fin n → F}
  {τ : Account n}
structure Invoice (F : Type) [Field F] (n : ℕ) where
  rows : ℕ
  color : Fin n → Bool
  init : Fin n → ℤ
  raw : Matrix (Fin n) (Fin n) F
  task : Account n
  hidden : Set (Fin n)
  floor : Fin n → ℕ

structure Restored (U₀ : Invoice F n) (g : Fin n → Fin n) (p : Fin n → ℤ)
    (h : Fin n → Pile F) (K D : Matrix (Fin n) (Fin n) F) (y₀ : Atlas F) : Prop where
  width : (Repair.printed y₀.1).1 = (n,U₀.rows)
  bound : U₀.rows ≤ n
  side : shade n y₀.1 = U₀.color
  prices : Carries p (evalAt n y₀.1.1.1.1.2) D
  preserves : Preserves D U₀.color U₀.color
  localD : Internal g D
  invert : IsUnit D
  table : ∃ M, StageAt U₀.task g y₀.1 y₀.2 (transport D K) M ∧
    Uncut.change (transport D K) M = U₀.raw
  protectedAt : ∀ i ∈ U₀.hidden,
    Reserve (U₀.floor i) (U₀.init i) (Repair.length (piles n y₀.1 i)) (leafPrice n y₀.1 i)
      ((Repair.length (h i):ℤ)-U₀.floor i)
  time : ∀ i, |leafPrice n y₀.1 i - U₀.init i| + (Repair.length (piles n y₀.1 i) : ℤ) ≤
    Repair.length (h i)

section
variable {U₀ : Invoice F n}

theorem shift_time (l : Restored U₀ r.child r.price h' K D (z,v))
    (y : Division r h h') (u : ∀ i : Fin n, Spent i z z' (r.hours i)) (i : Fin n) :
    |leafPrice n z' i - U₀.init i| + (Repair.length (piles n z' i) : ℤ) ≤
      Repair.length (h i) := by
  have e := u i
  unfold Spent at e
  have f := l.time i
  have o := y.length i
  have m := abs_sub_le (leafPrice n z' i) (leafPrice n z i) (U₀.init i)
  change |leafPrice n z i - U₀.init i| + (Repair.length (piles n z i) : ℤ) ≤ _ at f
  omega

theorem enter_root (l : Restored U₀ g p h K D y₀)
    (a : r.side = U₀.color) (s : AtRoot r e) : Fits r e y₀.1 :=
  ⟨by rw [l.width],by rw [l.width];exact l.bound,l.side.trans a.symm,s.1,s.2⟩

theorem color_root (l : Restored U₀ g p h K D y₀)
    (a : r.side = U₀.color) : Preserves D r.side r.side := by
  rw [a];exact l.preserves

end
theorem transport_rows (a : Rows ξ' (R+1) D z) (b : ShiftRows r ξ ξ' R)
    (t : ClosedAt r τ z z' v' K G M N) :
    Rows ξ R (G*D*r.change) z' := by
  constructor
  · rw [t.trials];exact (Nat.le_succ _).trans a.1
  intro j e
  have u := t.tracks j ((Nat.lt_succ_of_lt e).trans_le a.1) (D *ᵥ ξ' j)
    (by rw [Matrix.one_mulVec,a.2 j (Nat.lt_succ_of_lt e)])
  rw [u,b.2 j e,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,Matrix.mul_assoc]

/-! When a pass ends, the correction at the lower depth gives one at its parent depth. -/
section
variable {U₀ : Invoice F n}

set_option maxHeartbeats 800000 in
theorem Restored.close (l : Restored U₀ r.child r.price h' (transport r.change K) D (z,v))
    (y : Division r h h') (b : r.side = U₀.color)
    (t : ClosedAt r U₀.task z z' v' (transport D (transport r.change K)) G M N)
    (u : Carries r.old (evalAt n z'.1.1.1.2) (G*D*r.change))
    (o : Uncut.change (transport D (transport r.change K)) M = U₀.raw) :
    Restored U₀ r.top r.old h K (G*D*r.change) (z',v') := by
  refine ⟨t.tape.trans l.width,l.bound,?_,u,?_,
    (t.localG.comp (Layer.lift l.localD)).comp r.local_change,(t.unit.mul l.invert).mul r.unit,
    ⟨N,t.parent,?_⟩,?_,shift_time l y t.spent⟩
  · change shade n z' = _
    rw [shade,t.tape];exact l.side
  · rw [← b];exact preserves_mul r.preserve (preserves_mul (color_root l b) t.sides)
  · rw [← transport_comp,← transport_comp,t.link.change,o]
  intro i m
  have k := y.length i
  exact Reserve.mono (Reserve.trans (l.protectedAt i m) (t.offset i)) (by omega)

end

end NR53.Repair.Actual.Middle.Veil
