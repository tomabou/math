import Rank2.OnlineFrame.Search
import Rank2.Forest.FrameCode

/-! Complete the augmented basis using a bounded number of iterations.
Only the two scalar tables live in data registers. The label map is
fixed by the outcomes of the charged zero tests. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest.Frame.Program
open Code Run

variable {I J K : Type} [Field K] [DecidableEq K] [DecidableEq I]
    [Fintype I] [Online.Address I] [Online.Address J] [Fintype J] {A B : Wire} {x : A K} {g : Gauge K} {h t w b : ℕ}
    {M : Matrix I J K} {m : Bank A I J} {F : Data I J K}

abbrev Context (A : Wire) (I J : Type) := Both A (State I J)
abbrev Tail (A B : Wire) (I J : Type) := Labels I J → Code (Context A I J) B

def available (L : Labels I J) (p : I × J) : Code (Context A I J) Flag :=
  if (L p.1).isLeft then .flag false else Branch.nz ((Input.read .snd).rows p.1 p.2)

def repairCode (m : Bank A I J) (k : Tail A B I J) :
    ℕ → Labels I J → Code (Context A I J) B
  | 0,L => k L
  | t+1,L => Branch.sorted (available L) fun
    | none => k L
    | some p =>
      .seq (.pair .fst (exchangeCode (Bank.pull .fst m) (Input.read .snd) L p.1 (.inl p.2)))
        (repairCode m k t (Function.update L p.1 (.inl p.2)))

def repairH (n : ℕ) : ℕ → ℕ → ℕ
  | 0,h => h
  | t+1,h => repairH n t (exchangeH n h)

def repairW (n j t : ℕ) := t * (n*j*8 + stepW n j)
theorem repairH_ge (n t h : ℕ) : h ≤ repairH n t h := by
  induction t generalizing h with
  | zero => exact le_rfl
  | succ t ih => exact (exchangeH_ge n h).trans (ih _)

def wanted (F : Data I J K) (p : I × J) := !(F.labels p.1).isLeft && decide (F.rows p.1 p.2 ≠ 0)

omit [Online.Address I] [Online.Address J] [Fintype I] [Fintype J] [DecidableEq I] in
theorem wanted_iff (F : Data I J K) (p : I × J) :
    wanted F p = true ↔ Candidate F p.1 p.2 := by simp [Candidate,wanted]

omit [Online.Address I] [Online.Address J] [Fintype I] [Fintype J] [DecidableEq I] in
theorem missing_full (h : Branch.Found (wanted F) none) : Full F := by
  by_contra he
  obtain ⟨i,j,hi⟩ := can_insert he
  have hh := (wanted_iff F (i,j)).mpr hi
  rw [h (i,j)] at hh
  contradiction

omit [Online.Address I] [Online.Address J] [DecidableEq I] in
theorem test_meets (hb : Bounded g h F) (x : A K) (p : I × J) :
    Meets ((available F.labels p).run (height g) (x,state F)) (wanted F p) 7 h := by
  unfold available wanted
  cases h : (F.labels p.1).isLeft
  · exact Branch.nz_meets ((saved hb x).rows p.1 p.2)
  · simp [Code.run,Meets,Run.step]
variable {k : Tail A B I J} {P : B K → Prop}

theorem repair_runs (hv : Valid M F) (hf : Bounded g h F)
    (hh : 2 ≤ h) (hm : Delivers g m x M 14 h)
    (hr : M.rank ≤ count F.labels + t)
    (hk : ∀ G, Repairs M t F G → Bounded g (repairH (Fintype.card I) t h) G →
      Runs g (k G.labels) (x,state G) P w b) :
    Runs g (repairCode m k t F.labels) (x,state F) P
      (repairW (Fintype.card I) (Fintype.card J) t + w)
      (max (repairH (Fintype.card I) t h) b) := by
  induction t generalizing h F with
  | zero =>
    exact (hk F (.done 0 (hv.full hr)) hf).weaken (Nat.le_add_left ..) (le_max_right ..)
  | succ t ih =>
    let n := Fintype.card I
    let j := Fintype.card J
    have gh := repairH_ge n (t+1) h
    have hn := exchangeH_ge n h
    rw [repairCode]
    refine (Branch.sorted_runs (test_meets hf x)
      (v := stepW n j + (repairW n j t + w))
      (b := max (repairH n (t+1) h) b) ?_).weaken ?_ ?_
    · rintro (_|⟨i,u⟩) he
      · have hb' : Bounded g (repairH n (t+1) h) F :=
          ⟨hf.1.mono gh,hf.2.mono gh⟩
        exact (hk F (.done _ (missing_full he)) hb').weaken (by omega) (le_max_right ..)
      · have hi : Candidate F i u := (wanted_iff F (i,u)).mp he
        obtain ⟨ht,hg⟩ := exchange_meets (saved hf x) (hm.before (state F)) hh i (.inl u)
        have he' : M.rank ≤ count (exchange M F i (.inl u)).labels + t := by
          rw [improved hi]
          omega
        have hy := ih (hv.insert hi.2) hg (hh.trans hn) (hm.weaken le_rfl hn) he'
          (fun G hg hb => hk G (.next i u hi hg) hb)
        obtain ⟨z,hz,hp⟩ := hy
        have ha : Meets ((Code.fst (A := A) (B := State I J)).run (height g) (x,state F))
            x 0 0 := by simp [run,Meets,Run.pure]
        refine ⟨z,(seq_meets (pair_meets ha ht) hz).weaken ?_ ?_,hp⟩
        · exact le_of_eq (by simp [n,j])
        · have := repairH_ge n t (exchangeH n h)
          rw [repairH]
          unfold n at *
          omega
    · rw [Fintype.card_prod]
      unfold n j repairW
      rw [Nat.succ_mul]
      omega
    · exact max_le (gh.trans (le_max_left ..)) le_rfl

end Rank2.Forest.Frame.Program
