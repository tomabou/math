import Rank2.Forest.Sample
import Rank2.Forest.Walk

/-! Once the pair is found, only three probe choices and the finitely
many coefficients on those two sites need be searched. The resulting
mark is specialized to its actual probe and coefficient. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.PairScan
open Internal Circuit Run

variable {m : ℕ} {J K : Type} [Field K] {i j u v : Fin m}
    {a : Left m K} {b : Right m K} {C : Mid m K} {R : Matrix (Line m) J K}
    {c : Trio J}

abbrev Pick := Option Bool × Bool × Bool × Tag

def pickSite (u v : Fin m) (e : Bool) := if e then v else u

theorem picked (u v : Fin m) (e : Bool) : pairMask u v (pickSite u v e) = true := by
  cases e <;> simp [pairMask,pickSite]

theorem pickable (hi : pairMask u v i = true) : ∃ e, pickSite u v e = i := by
  rcases pair_cases hi with rfl|rfl
  · exact ⟨false,rfl⟩
  · exact ⟨true,rfl⟩

def mark (c : Trio J) (u v : Fin m) (p : Pick) : Mark J u v :=
  ⟨c p.1,pickSite u v p.2.1,pickSite u v p.2.2.1,p.2.2.2,picked ..,picked ..⟩

def target (k : Mark J u v) : Target m (Option J) := ⟨k.i,k.j,k.c,k.tag⟩

def augmented (R : Matrix (Line m) J K) (b : Right m K) : Matrix (Line m) (Option J) K :=
  Matrix.of fun i j => j.elim (b i ()) (R i)

theorem actual_augmented (R : Matrix (Line m) J K) (b : Right m K) (j) :
    actual (augmented R b) j = Forest.extend b (actual R) j := by
  cases j <;> rfl

def Failed (a : Left m K) (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K)
    (k : Mark J u v) := (target k).fails a C (augmented R b)

theorem failure_iff (k : Mark J u v) :
    Failed a C b R k ↔ Tag.coeff a C (Forest.extend b (actual R) k.c) k.i k.j k.tag ≠ 0 := by
  rw [Failed,Target.fails,actual_augmented]
  rfl

theorem Failed.local_bad {k : Mark J u v} (h : Failed a C b R k) :
    ¬Local a C (Forest.extend b (actual R) k.c) (pairMask u v) :=
  Tag.small _ _ _ _ _ _ _ k.first k.second ((failure_iff k).mp h)

theorem choices (h : Miss a C b R c u v) : ∃ p, Failed a C b R (mark c u v p) := by
  obtain ⟨j,hj⟩ := h
  obtain ⟨s,t,hs,ht,q,hq⟩ := Tag.fail hj
  obtain ⟨r,rfl⟩ := pickable hs
  obtain ⟨k,rfl⟩ := pickable ht
  exact ⟨(j,r,k,q),(failure_iff _).mpr hq⟩

variable {A B : Wire} [DecidableEq K] {x : A K} {g : Gauge K} {w h t s : ℕ}
    {z : Sample A m (Option J)} {Q : B K → Prop}
    {k : Mark J u v → Code A B}

def scan (z : Sample A m (Option J)) (c : Trio J) (u v : Fin m)
    (k : Mark J u v → Code A B) (fallback : Code A B) :=
  Branch.pick (fun r => z.flag (target (mark c u v r))) Finset.univ.toList
    (fun r => k (mark c u v r)) fallback

def work (w : ℕ) := 60*(Sample.work w + 1)

theorem scan_runs (fallback : Code A B) (hz : z.Ready g x a C (augmented R b) w h)
    (hm : Miss a C b R c u v)
    (hk : ∀ r, Failed a C b R r → Runs g (k r) x Q t s) :
    Runs g (scan z c u v k fallback) x Q (work w+t) (max (Sample.peak h) s) := by
  obtain ⟨r,hr⟩ := choices hm
  have hcard : (Finset.univ.toList (α := Pick)).length = 60 := by
    simp [Pick]
  rw [work,← hcard]
  unfold scan
  exact Branch.pick_prop
    (fun p => let y := mark c u v p
              Tag.coeff a C (actual (augmented R b) y.c) y.i y.j y.tag ≠ 0)
    fallback (fun _ _ => Sample.flag_ok hz _) ⟨r,by simp,hr⟩
    (fun p _ hp => hk _ hp)

end Rank2.Forest.PairScan
