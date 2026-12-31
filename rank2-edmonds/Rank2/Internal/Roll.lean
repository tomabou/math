import Rank2.Internal.Turn

/-! A static loop over the coordinates. Slot numbers run downwards.
Every time the remaining length is divisible by the block size the
two ledgers are refreshed before the step. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Bridge.Storage
open Surface Transfer Pencil Polynomial
open Forest (Tree)

variable {m d k : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {h c j N w H l : ℕ} {z : Fin d → K}
    {a : Left m K} {B S W : Mid m K} {b : Right m K}
    {T : Tree (Support.all m)} {Y : Twin m k K} {r : Fin m}
    {F : Book.Rebuild m k} {q : Avoid d m} {P : ℕ[X]}

def pending (Y : Twin m k K) (l : List (Fin m)) : Prop :=
  ∀ r, r ∉ l → Y.u r = Y.v r

def free (Y : Twin m k K) (n : ℕ) : Prop :=
  ∀ i : Fin k, i.val < n → Y.Vacant i

def dummy (r : Fin m) : Continue d m k :=
  .pair .fst (.pair (.seq (.seq .snd .fst) .fst)
    (.pair (.seq (.seq (.seq .snd .fst) .snd) .fst)
      (.pair (.addr r) (.pair (.addr r) (.addr r)))))

def roll (F : Book.Rebuild m k) (q : Avoid d m) (hk : 0 < k) (r₀ : Fin m) :
    List (Fin m) → Continue d m k
  | [] => dummy r₀
  | r :: rs =>
    let i : Fin k := ⟨rs.length%k, Nat.mod_lt _ hk⟩
    let Q := turn F q i r (roll F q hk r₀ rs)
    if k ∣ rs.length+1 then .seq (refresh F) Q else Q

def rollW (m k l w n : ℕ) := n * turnW m k l + n/k * refreshW m k w
def costW (m k l w : ℕ) := rollW m k l w m + reportW m k w

omit [DecidableEq K] in
theorem pending.push {rs : List (Fin m)} (h : pending Y (r :: rs)) (i : Fin k) (t : K) :
    pending (Y.push i r t) rs := by
  intro p hp
  by_cases he : p = r
  · simp [Twin.push,he]
  · simp [Twin.push,he,h p (by simp [he,hp])]

omit [DecidableEq K] in
theorem free.push {i : Fin k} (h : free Y (i.val+1)) (r : Fin m) (t : K) :
    free (Y.push i r t) i.val := by
  intro p hp
  exact (h p (by omega)).push (by omega) r t

theorem succ_remainder {n : ℕ} (hk : 0 < k) (hn : ¬ k ∣ n+1) :
    (n+1)%k = n%k+1 := by
  rw [← Nat.mod_add_mod]
  have he := Nat.mod_lt n hk
  apply Nat.mod_eq_of_lt
  by_contra hh
  have e : n%k + 1 = k := by omega
  apply hn
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod,e,Nat.mod_self]

theorem roll_ok (hz : Stage.Alphabet g c z) (hf : MM.Valid F w H)
    (hi : m*2+1 ≤ N) (hk : k*2 ≤ N) (hq : Fast.Avoids q l P)
    (hk' : 0 < k) (r₀ : Fin m) (rs : List (Fin m))
    (hy : Y.Holds g c h j T a B b S W)
    (he : pending Y rs) (hu : free Y (rs.length%k)) :
    Reports g c z T B b (roll F q hk' r₀ rs) (Y.pack z T.parent)
      (rollW m k l w rs.length + reportW m k w) (turnH P m k c j N H) := by
  induction rs generalizing Y S W with
  | nil =>
    exact False.elim (hy.duel.ne (funext (fun i => he i (by simp))))
  | cons r rs ih =>
    let i : Fin k := ⟨rs.length%k, Nat.mod_lt _ hk'⟩
    have step {Y : Twin m k K} {S W : Mid m K} (hy : Y.Holds g c h j T a B b S W)
        (he : pending Y (r :: rs)) (hu : free Y (i.val+1)) :
        Reports g c z T B b (turn F q i r (roll F q hk' r₀ rs)) (Y.pack z T.parent)
          (turnW m k l + rollW m k l w rs.length + reportW m k w) (turnH P m k c j N H) := by
      have hv := turn_ok hy hz hf hi hk hq (i := i) (hu i (by omega)) r
        (Q := roll F q hk' r₀ rs) (e := rollW m k l w rs.length)
        (G := turnH P m k c j N H) (fun {t _ _} ha =>
          ih ha (he.push i t) (hu.push (i := i) r t))
      exact hv.weaken le_rfl (max_le le_rfl le_rfl)
    rw [roll,List.length_cons] at *
    by_cases hm : k ∣ rs.length+1
    · simp only [hm,ite_true]
      have hd := step hy.reset he (fun p _ => Y.reset_vacant p)
      have hr := refresh_ok hy hz hf hi hk
      apply (Reports.bind hr hd).weaken
      · unfold rollW
        rw [Nat.succ_div,ite_eq_left hm,Nat.succ_mul,Nat.succ_mul]
        omega
      · exact max_le (le_max_of_le_right (le_max_right _ _)) le_rfl
    · simp only [hm,ite_false]
      rw [succ_remainder hk' hm] at hu
      apply (step hy he hu).weaken _ le_rfl
      unfold rollW
      rw [Nat.succ_div,ite_eq_right hm,Nat.succ_mul,Nat.add_zero]
      omega

def align (F : Book.Rebuild m k) (q : Avoid d m) (hk : 0 < k) (r₀ : Fin m) :
    Continue d m k := roll F q hk r₀ (List.finRange m)

theorem align_ok (hz : Stage.Alphabet g c z) (hf : MM.Valid F w H)
    (hi : m*2+1 ≤ N) (hk : k*2 ≤ N) (hq : Fast.Avoids q l P)
    (hk' : 0 < k) (r₀ : Fin m)
    (hy : Y.Holds g c h j T a B b S W) (hu : ∀ i, Y.Vacant i) :
    Reports g c z T B b (align F q hk' r₀) (Y.pack z T.parent)
      (costW m k l w) (turnH P m k c j N H) := by
  simpa only [align,costW,List.length_finRange] using
    roll_ok hz hf hi hk hq hk' r₀ (List.finRange m) hy
      (fun i he => False.elim (he (by simp))) (fun i _ => hu i)

end Rank2.Internal.Bridge.Storage
