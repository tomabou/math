import NR15.Spindle.Access
import NR15.SweepScan.Bargain
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Rake

open NR53 NR53.Front NR15.Scan Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {i j k l n m h r t : ℕ} {a : Desk F} {x : Front.Data F}
  {seed : Desk F} {z : Front.Job F} {K : Mem Bool} {σ w : Mem ℕ}
variable {c : Window} {d : Desk F} {e : Window}

theorem fits_of (valid : x.1.2 ≤ x.1.1)
    (names : ∀ i < x.1.1, x.2.1 (x.2.1 i) = x.2.1 i) (h : ℕ) : Fit x h (choose x h) := by
  refine ⟨valid,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rcases picked x h i with u|⟨_,_,_,v,w,d,y,z⟩
    · rw [u,u]
    have b : inside x h (Scan.repr x (choose x h) i) := by simp [inside,w,d]
    rw [Scan.repr,ite_eq_left v,choose,ite_eq_left v,ite_eq_left b,y]
    exact z.symm
  · intro i
    rcases picked x h i with u|⟨u,_,_,v,_⟩
    · rw [u]
    exact iff_of_true v u
  · intro i
    rcases picked x h i with u|⟨_,_,_,_,_,_,u,_⟩
    · rw [u]
    simpa [tone] using u
  · intro i
    rcases picked x h i with u|⟨_,p,_,_,q,_⟩
    · rw [u]
    exact q.trans p.symm
  · intro j v i
    have b := names j v
    rcases picked x h i with u|⟨_,p,t,_,q,r,_⟩
    · rw [u]
    constructor
    · intro e
      rw [e,b] at q
      exact (r (e.trans q)).elim
    · intro e
      rw [e,b] at p
      exact (t (e.trans p)).elim
  · intro i v
    rcases picked x h i with u|⟨_,p,_⟩
    · simp [keep,u] at v
    exact p

theorem pay_core (s : ι → Draft F) (e : ι → Desk F)
    (v : ∀ i, Core (e i) (s i).1 (s i).2.2)
    (g : ∀ i, Fit (s i).1 (s i).2.1 (s i).2.2)
    (u : ∀ i, (ticket (s i).1 (s i).2.2:ℝ) ≤ T i) :
    Paid F (fun i => (s i,e i)) (fun i => sequence (e i) (s i).1 (count (s i).1)) T := by
  have j (i) : ((s i).1.1.1:ℝ) + 1 + (s i).1.1.2 ≤ T i := by
    apply le_trans _ (u i)
    exact_mod_cast less _ _
  have b : Budget T := fun i => by linarith [j i,Nat.cast_nonneg (α:=ℝ) (s i).1.1.1,Nat.cast_nonneg (α:=ℝ) (s i).1.1.2]
  have p (i) : ((s i).1.1.1:ℝ)+1 ≤ T i := by linarith [j i,Nat.cast_nonneg (α:=ℝ) (s i).1.1.2]
  have q (i) : ((s i).1.1.2:ℝ) ≤ T i := by linarith [j i,Nat.cast_nonneg (α:=ℝ) (s i).1.1.1]
  have e₀ := (pay_init s e b p q).pair (Paid.input.fst.seq (fix_fuel.paid _ b))
  have z := e₀.seq ((Pool.loop.pull (fun i => coreProgram (v i) (g i))).mono
    (fun i => le_trans (by
      change (total (s i).1 (s i).2.1 (s i).2.2 (e i) (init (s i).1 (s i).2.2 (e i)):ℝ)+1 ≤ _
      exact_mod_cast total_le (g i) _ _) (u i)))
  have y := z.fst.fst.pair (z.fst.snd.snd.fst.pair z.snd.fst)
  exact (y.seq (pay_up _ b (fun i => by
    change ((s i).1.1.1:ℝ) ≤ _
    linarith [p i]))).congr (fun i => up_down (g i) ((v i).safe (g i) le_rfl))




end NR15.Rake
