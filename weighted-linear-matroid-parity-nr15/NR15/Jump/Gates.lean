import NR15.Jump.Chain
import NR53.Budget
import NR53.Argmax
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Jump

open NR53 Finset
variable {F : Type} [Field F] [DecidableEq F] {ι : Type*} {T : ι → ℝ}
  {n m i j k u v w l : ℕ} {r s K : Mem Bool} {a : Mem ℕ}

def graft (r : Mem Bool) (n i : ℕ) (a : Mem ℕ) :=
  let j := n-(i+1)
  store a j (if r j then j else a (j+1))

def jumps (r : Mem Bool) (n : ℕ) := scan (fun _ => n) (graft r n) n

theorem cross (u : i ≤ n) (v : n-i ≤ j) (w : j ≤ n) :
    First r n j (scan (fun _ => n) (graft r n) i j) := by
  induction i generalizing j with
  | zero =>
    have : j = n := by omega
    subst j
    exact ⟨le_rfl,le_rfl,Or.inl rfl,fun _ p q => (Nat.not_lt.mpr p q).elim⟩
  | succ i ih =>
    rw [scan,graft]
    by_cases e : j = n-(i+1)
    · rw [← e,store_same]
      cases a : r j
      · rw [ite_eq_right (by decide)]
        obtain ⟨t,l,q,g⟩ := ih (by omega) (j:=j+1) (by omega) (by omega)
        refine ⟨(Nat.le_succ j).trans t,l,q,?_⟩
        intro k b c
        rcases b.eq_or_lt with rfl|b
        · exact a
        exact g k b c
      rw [ite_eq_left rfl]
      exact ⟨le_rfl,w,Or.inr a,fun _ p q => (Nat.not_lt.mpr p q).elim⟩
    rw [store_other _ _ e]
    exact ih (by omega) (by omega) w

theorem jump (r : Mem Bool) (l : i ≤ n) : First r n i (jumps r n i) :=
  cross le_rfl (by omega) l

def tabId (n : ℕ) := tab 0 (n+1) id

theorem start (K : Mem Bool) (n : ℕ) : Chain K (fun _ => true) n (tabId n) := by
  have g (j) (h : j ≤ n) : tabId n j = j := by
    simp [tabId,tab,show j < n+1 by omega]
  refine ⟨fun _ _ => rfl,fun i h _ => ?_,fun i h _ => g i h⟩
  rw [g i h]
  exact ⟨le_rfl,h,Or.inr rfl,fun _ p q => (Nat.not_lt.mpr p q).elim⟩

theorem pay {X : Type} {d : ι → X} {r : X → Mem Bool} {n : X → ℕ}
    (u : Fixed F r) (v : Fixed F n) (b : Budget T)
    (q : ∀ i, ((n (d i)):ℝ)+1 ≤ T i) :
    Paid F d (fun i => (jumps (r (d i)) (n (d i)), tabId (n (d i)))) T := by
  have y := Fixed.var (F:=F) (X:=(X × ℕ) × Mem ℕ)
  have j := (y.fst.fst.seq v).dec (y.fst.snd.inc (.num 1))
  have z := ((y.fst.fst.seq u).get j).branch j (y.snd.get (j.inc (.num 1)))
  exact (v.payScan v.empty (y.snd.put j z) d b (fun i => by linarith [q i])).pair
    ((v.inc (.num 1)).payTab (.num 0) Fixed.right d b (fun i => by simpa using q i))


end NR15.Jump
