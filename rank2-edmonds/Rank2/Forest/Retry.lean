import Rank2.Forest.Receipt

/-!
# Geometric retries with budgeted work on the realized branch
No trial is charged more than the branch's final scale. This loses
one logarithm and avoids charging the largest possible support on a
branch where the first comparison succeeded.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Retry
open Internal Circuit Secant Component Run Code Charge
open scoped Classical

variable {A : Wire} {m n s w d h U R k : ℕ} {J T K H : Type}
    [Field K] [DecidableEq K] {a : A K} {g : Gauge K}
    {x y : Fin m → K} {cost bill : ℕ → ℕ}
    {P : Palette m J T K} {E : Engine d m J}
    {q : Depot A m J T} {D : Deck m H} {F : Atlas m H} {c : J} {W : Support m}
    {z : Fin d → K} {l : List (Test (Key m J T))} {Z : Code A (Point d)}
    [Fintype H] [Online.Address H] [Fintype J]

abbrev Process (A : Wire) (m : ℕ) (H : Type) :=
  ℕ → Deck m H → Flow (Both A (Point m)) (fun _ : Receipt m H => Point m)

def next (hd : 15 ≤ d) (F : Atlas m H) (c : J) (E : Engine d m J) (n U : ℕ)
    (Z : Code A (Point d)) (q : Depot A m J T) (l : List (Test (Key m J T)))
    (k : Process A m H) : Process A m H :=
  fun s D => ((round hd F c E n U s (.seq .fst Z) (q.pull .fst) D l .snd).save .fst).bind
    fun o => match o with
    | .commit changes => .send ⟨s,D,changes⟩ .snd
    | .again D' => k (4*s) D'

def loop (hd : 15 ≤ d) (F : Atlas m H) (c : J) (E : Engine d m J) (n U : ℕ)
    (Z : Code A (Point d)) (q : Depot A m J T) (l : List (Test (Key m J T))) :
    ℕ → Process A m H
  | 0 => fun _ _ => Flow.fail
  | k+1 => next hd F c E n U Z q l (loop hd F c E n U Z q l k)

theorem loop_ok (hd : 15 ≤ d)
    (he : Setup E g h n U R cost bill F c P x l Z q a z)
    (hu : Current F c g h z P x W l s D y)
    (hk : m+1 ≤ 2^k*s) :
    Flows g (loop hd F c E n U Z q l (k+1) s D) (a,y) (fun r t u =>
      Done F c g h z P x W l s D r t ∧ u ≤ (k+1)*roundW n (bill r.last)) R := by
  induction k generalizing s D y with
  | zero =>
    rw [loop,next]
    refine Flows.bind_same (he.trial hd hu) ?_
    rintro (C|D') ⟨a',t⟩ v ⟨⟨ha,hv⟩,hw⟩
    · exact Flows.send (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩
        ⟨⟨hv,le_rfl,.inl ⟨rfl,rfl⟩⟩,by simpa using hw⟩
    · rw [pow_zero,one_mul] at hk
      exact (round_stop he.stable hk hv).elim
  | succ k ih =>
    rw [loop,next]
    refine Flows.bind_same (he.trial hd hu) ?_
    rintro (C|D') ⟨a',t⟩ v ⟨⟨ha,hv⟩,hw⟩
    · exact Flows.send (w := 0) ⟨rfl,le_rfl,Nat.zero_le _⟩
        ⟨⟨hv,le_rfl,.inl ⟨rfl,rfl⟩⟩,hw.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))⟩
    · change a' = a at ha
      subst a'
      have hk' : m+1 ≤ 2^k*(4*s) := by
        rw [pow_succ,Nat.mul_assoc] at hk
        exact hk.trans (Nat.mul_le_mul_left _ (by omega))
      refine Flows.change (ih hv.1 hk') ?_
      rintro r y' t' ⟨hr,ht⟩
      refine ⟨hr.back hv.2,?_⟩
      have hh := hw.trans (round_mono n (he.mono (show s ≤ r.last by have := hr.ge; omega)))
      rw [Nat.succ_mul (k+1)]
      omega

theorem run (hd : 15 ≤ d) (he : Setup E g h n U R cost bill F c P x l Z q a z)
    (hu : Current F c g h z P x W l s D y) (hs : 0 < s) :
    Flows g (loop hd F c E n U Z q l (n+2) s D) (a,y) (fun r t u =>
      Done F c g h z P x W l s D r t ∧ u ≤ (n+2)*roundW n (bill r.last)) R := by
  have hk : m+1 ≤ 2^(n+1)*s := by
    have hi := he.levels
    apply le_trans _ (Nat.le_mul_of_pos_right _ hs)
    rw [pow_succ]
    have : 0 < 2^n := by positivity
    omega
  exact loop_ok hd he hu hk

end Rank2.Forest.Retry
