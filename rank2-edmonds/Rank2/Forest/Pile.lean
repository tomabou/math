import Rank2.Forest.Fold

/-!
# Balanced realization of a finite family of proposals
At one depth each proposed position and each test contributes once.
Unequal lengths and overlapping supports are allowed.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Circuit.Job
open Internal Component Run Code

variable {A : Wire} {m d n w v u : ℕ} {K J T : Type} [Field K] [DecidableEq K] [Fintype J]
    {g : Gauge K} {E : Engine d m J} {L : Capacity} {a : A K} {B : Support m}
    {P : Palette m J T K} {x : Fin m → K} {z : Fin d → K} {Z : Code A (Point d)}
    {l : List (Job A m J T)}

def pile (E : Engine d m J) (Z : Code A (Point d)) :
    ℕ → (l : List (Job A m J T)) →
      Desk A m J T (count (footprint l)) → Code A (Point m)
  | _, [], q => q.center
  | 0, j::_, _ => j.atPoint
  | n+1, j::r, q =>
    let l := j::r
    Desk.fold E Z (footprint l) (volume l) q (tests (first l)) (tests (last l))
      (pile E Z n (first l) (q.narrow (narrow (first_sub l))))
      (pile E Z n (last l) (q.narrow (narrow (last_sub l))))

def work (L : Capacity) (n v : ℕ) := 14*(n+1)*v*L.rate

omit [Fintype J] in
theorem combine_cost (h : 0 < volume l) (n : ℕ) :
    (work L n (volume (first l)) + work L n (volume (last l))) +
      blendW L (count (footprint l)) (volume l) ≤ work L (n+1) (volume l) := by
  have hs := volume_bound l
  have he := blendW_le (L := L) (v := count (footprint l)) (u := volume l) (by omega)
  have hh : blendW L (count (footprint l)) (volume l) ≤ 14*volume l*L.rate := by
    calc
      _ ≤ 7*((volume l+1)*L.rate) := he
      _ ≤ 7*((volume l+volume l)*L.rate) := by gcongr; omega
      _ = _ := by ring
  rw [work,work,←Nat.add_mul,←Nat.mul_add,volumes,work]
  refine (Nat.add_le_add_left hh _).trans_eq ?_
  ring

theorem pile_ok {q : Desk A m J T (count (footprint l))}
    (hq : Loaded g L (v+1) q a P x (points (footprint l)))
    (hE : Rated E L) (hz : Alphabet g L Z a z)
    (hs : count (footprint l) ≤ L.size) (hw : volume l ≤ L.length)
    (hn : l.length ≤ 2^n) (hl : ∀ j ∈ l, Good g L a P x j) :
    Runs g (pile E Z n l q) a (Offer g L.point P x (footprint l) (tests l))
      (work L n (volume l)) L.peak := by
  induction n generalizing l with
  | zero =>
    cases l with
    | nil =>
      exact ⟨x,hq.desk.center.run.weaken (Nat.zero_le _) hE.height_le,
        Offer.origin hq.point _ clear_nil⟩
    | cons j l =>
      have hh : l = [] := List.length_eq_zero_iff.mp (by simpa using hn)
      subst l
      rw [pile,footprint_cons,footprint_nil,joint_blank,tests_cons,tests_nil,List.append_nil]
      refine Runs.weaken (hl j (by simp)) ?_ le_rfl
      unfold work
      apply Nat.mul_le_mul_right
      rw [volume_cons]
      omega
  | succ n ih =>
    cases l with
    | nil =>
      exact ⟨x,hq.desk.center.run.weaken (Nat.zero_le _) hE.height_le,
        Offer.origin hq.point _ clear_nil⟩
    | cons j r =>
      let l := j::r
      have hv := volumes l
      have hi := volume_bound l
      have hf := volume_bound (first l)
      have ht := volume_bound (last l)
      have hh : volume l ≤ L.length := hw
      have hs' : 0 < volume l := by rw [show l = j::r from rfl,volume_cons]; omega
      have hf' := narrow (first_sub l)
      have ht' := narrow (last_sub l)
      have ha := ih (hq.narrow hf') (hf'.count_le.trans hs) (by omega)
        (halves_le hn).1 (fun i hi => hl i (first_sub l hi))
      have hb := ih (hq.narrow ht') (ht'.count_le.trans hs) (by omega)
        (halves_le hn).2 (fun i hi => hl i (last_sub l hi))
      have ha' := ha.change (Q := Offer g L.point P x (footprint l) (tests (first l)))
        (fun _ h => h.mono hf')
      have hb' := hb.change (Q := Offer g L.point P x (footprint l) (tests (last l)))
        (fun _ h => h.mono ht')
      have he := hq.fold (B := footprint l) hE hz hs (u := volume l) (by omega) hw (by omega) (by omega) ha' hb'
      rw [tests_split] at he
      exact (he.change (fun _ h => h.1)).weaken (combine_cost hs' n) le_rfl

end Rank2.Forest.Circuit.Job
