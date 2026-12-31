import Rank2.Internal.Translation

/-! Before invoking a compressed principal test, verify the local
conditions of the newly shifted instance by all pairs. A failed
test is already lifted to a witness in the full shifted instance. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Sack.Spin
open Cut

variable {m d h : ℕ} {K : Type} [Field K] [DecidableEq K]
    {g : Gauge K} {z : Fin d → K} {a : Left m K} {C : Mid m K} {b : Right m K}

def double (p : Fin m × Fin m) : Fin 2 → Fin m := ![p.1,p.2]

theorem double_covers (p : Fin m × Fin m) :
    Bundle.Covers (double p) (pairMask p.1 p.2) := by
  intro i
  simp only [pairMask,decide_eq_true_eq]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  · rintro ⟨j,rfl⟩
    fin_cases j
    · left; rfl
    · right; rfl

omit [DecidableEq K] in
theorem pairs_local (he : ∀ i j, Vanishes a C b (pairMask i j) 0) :
    Local a C b (Support.all m) where
  single i _ := (he i i).local_conditions.single i (by simp [pairMask])
  pair i j h _ _ := (he i j).local_conditions.pair i j h (by simp [pairMask]) (by simp [pairMask])

def search (hd : 6 ≤ d) (m : ℕ) : Inspect (Docket d m) m :=
  Frag.seek (fun p => Docket.detect .arg (fun i => .addr (double p i)) hd)
    (fun p => Docket.give .arg (fun i => .addr (double p i)) hd) (noWitness m)

def searchW (m : ℕ) := m*m*(Read.detectW 2 42 + 1) + (Read.produceW m 2 42 + (1+m*3))
def searchH (h : ℕ) := max (Read.detectH 2 h) (max (Read.produceH 2 h) 2)

theorem search_ok (hv : Docket.Valid g h .arg (Docket.data z a C b) z a C b) (hd : 6 ≤ d) :
    Checks g (search hd m) (Docket.data z a C b) a C b (Local a C b (Support.all m))
      (searchW m) (searchH h) := by
  have hs (p : Fin m × Fin m) :
      Addresses g (fun i => .addr (double p i)) (Docket.data z a C b) (double p) :=
    fun i => (Cost.addr g (Docket.data z a C b) (double p i)).weaken (by decide) le_rfl
  have ht (p : Fin m × Fin m) := (hv.detect_ok hd (hs p) (double_covers p)).weaken
    le_rfl (show Read.detectH 2 h ≤ searchH h from le_max_left ..)
  have hj : Fintype.card (Fin m × Fin m) = m*m := by simp
  rw [searchW,← hj]
  refine Checks.seek ht (fun p he => ?_) (fun he => ?_)
  · exact ((Checks.answer (hv.give_ok hd (hs p) (double_covers p) he)).imp
      Vanishes.local_conditions).weaken (Nat.le_add_right ..)
      ((le_max_left ..).trans (le_max_right ..))
  · exact (Checks.pass g _ (pairs_local (a := a) (C := C) (b := b)
      (fun i j => not_not.mp (he (i,j))))).weaken
      (Nat.le_add_left ..) ((le_max_right ..).trans (le_max_right ..))

end Rank2.Internal.Sack.Spin

