import NR15.Tier.RpReverse
import NR15.Tier.RqClock
import NR53.TieLabMidStack

/-! The dyadically scheduled ascent. -/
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
  {book book' : Mem Segment}

def retrace (p : ℕ) (book : Mem Segment) : ℕ → Atlas F → Atlas F
  | 0, y => y
  | k+1, y => retrace p book k (climbUp y k (span p k) (book k))

theorem retrace_congr (T : ℕ) (c : ∀ j < R, book j = book' j) (y : Atlas F) :
    retrace T book R y = retrace T book' R y := by
  induction R generalizing y with
  | zero => rfl
  | succ R ih =>
    rw [retrace,retrace,c R (Nat.lt_succ_self _)]
    exact ih (fun j h => c j (Nat.lt_succ_of_lt h)) _

theorem retrace_step (T : ℕ) (c : ∀ j < R, book' j = book j)
    (f₀ : book' R = e) (y : Atlas F) :
    retrace T book' (R+1) y = retrace T book R (climbUp y R (span T R) e) := by
  rw [retrace,f₀,retrace_congr _ c]

def Bridge (S : Outline F n) (color : Fin n → Bool)
    (T R : ℕ) (book : Mem Segment) (ξ : ℕ → Fin n → F)
    (g : Fin n → Fin n) (p : Fin n → ℤ) (h : Fin n → Pile F)
    (K : Matrix (Fin n) (Fin n) F) :=
  ∀ (U₀ : Invoice F n), color = U₀.color →
    ∀ (D : Matrix (Fin n) (Fin n) F) (y : Atlas F),
      Restored U₀ g p h K D y → Rows ξ R D y.1 →
      ∃ D₀, Restored U₀ S.pin S.price S.pile S.table D₀ (retrace T book R y)

theorem Bridge.start (color : Fin n → Bool) (T : ℕ)
    (book : Mem Segment) (ξ : ℕ → Fin n → F) (S : Outline F n) :
    Bridge S color T 0 book ξ S.pin S.price S.pile S.table :=
  fun _ _ _ _ c _ => ⟨_,c⟩


section
variable {U₀ : Invoice F n}

set_option maxHeartbeats 850000 in
theorem Restored.parent (l : Restored U₀ r.child r.price h' (transport r.change K) D y₀)
    (q : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Division r h h') (b₀ : r.side = U₀.color)
    (m : ∀ i, r.hours i ≤ T) (t : AtRoot r e)
    (a : Rows ξ' (R+1) D y₀.1) (c : ShiftRows r ξ ξ' R) :
    let y := climbUp y₀ R T e
    ∃ D', Restored U₀ r.top r.old h K D' y ∧ Rows ξ R D' y.1 := by
  obtain ⟨z,v⟩ := y₀
  obtain ⟨M,u,o⟩ := l.table
  obtain ⟨G,N,j,w⟩ := u.ascend (enter_root l b₀ t) m q l.localD l.prices
    (color_root l b₀) (a.signal c)
  exact ⟨_,l.close d₀ b₀ j w o,transport_rows a c j⟩

end

/-! The saved segment, its residual trial row and the older rows give the induction step for the inverse traversal. -/
section
variable {S : Outline F n}

theorem Bridge.step (l : Bridge S r.side T R book ξ r.top r.old h K)
    (q : SoundAt r.top r.price r.child (transport r.change K))
    (d₀ : Division r h h')
    (m : ∀ i, r.hours i ≤ span T R) (t : AtRoot r (book' R))
    (u : ∀ k < R, book' k = book k) (c : ShiftRows r ξ ξ' R) :
    Bridge S r.side T (R+1) book' ξ' r.child r.price h' (transport r.change K) := by
  intro U₀ b D y z a
  obtain ⟨G,w,f⟩ := z.parent q d₀ b m t a c
  rw [retrace_step T u rfl]
  exact l U₀ b G _ w f

end

end NR53.Repair.Actual.Middle.Veil
