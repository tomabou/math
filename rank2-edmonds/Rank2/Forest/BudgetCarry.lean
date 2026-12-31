import Rank2.Forest.BudgetExtra

/-! Final boundary decision. On a live continuation the counter
returned here is the one written into the next lane. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Code Run
open scoped Classical

namespace Epoch.Meter
open BudgetCode Bfs.Device Internal Transfer Space

variable {m p d n r : ℕ} {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {s : Lane m p} {e : Departure s}

def readBack (m b : ℕ) : Flow (Both A Index) (fun _ : Option ℕ => A) :=
  .branch (.le .snd (.number b))
    ((recoverNat (width m+1) .snd).bind fun t => .send (some t) .fst)
    (.send none .fst)

theorem read_back (g : Gauge K) (x : A K) {b : ℕ} (hb : b ≤ width m) (t : ℕ) :
    Arrives g (readBack m b) (x,t) (fun o z => o = (if t ≤ b then some t else none) ∧ z = x)
      (3 + (depthBound (width m+1)*3 + 0)) 0 := by
  refine CapList.decideBranch (w:=2) (c:=decide (t ≤ b)) ⟨rfl,le_rfl,le_rfl⟩ ?_
  by_cases hi : t ≤ b
  · rw [ite_eq_left (decide_eq_true hi)]
    have hr : Meets ((Code.snd (A:=A) (B:=Index)).run (height g) (x,t)) t 0 0 :=
      ⟨rfl,le_rfl,le_rfl⟩
    refine Arrives.bind (b:=0) (v:=0)
      (recoverNat_ok hr (show t < width m+1 by omega)) ?_
    rintro _ _ ⟨ht,rfl⟩
    exact Arrives.send ⟨rfl,le_rfl,le_rfl⟩ ⟨by rw [ht,ite_eq_left hi],rfl⟩
  rw [ite_eq_right (by simpa using hi : ¬decide (t ≤ b) = true)]
  exact Arrives.send ⟨rfl,Nat.zero_le _,le_rfl⟩ ⟨(ite_eq_right hi).symm,rfl⟩

def budget (D : Swing e) (b : ℕ) : Select A (Option ℕ) :=
  (frozenFlags e.flight.ledger).bind fun flags =>
    .keep (accountWith D flags) (readBack m b)

theorem budget_ok (g : Gauge K) (x : A K) (D : Swing e) {b : ℕ} (hb : b ≤ width m) :
    Selects g (budget D b) x (fun o => o = (if D.spent ≤ b then some D.spent else none))
      (price m) 0 := by
  refine (Selects.bind (v:=2000*width m*levels m + (3 + (depthBound (width m+1)*3 + 0))) (b:=0)
    (flags_ok g x e.flight.ledger) ?_).weaken ?_ le_rfl
  · rintro _ rfl
    exact Arrives.keep (account_ok g x D) (read_back g x hb _)
  have ht : depthBound (width m+1) ≤ width m+1 :=
    Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) Nat.lt_two_pow_self
  unfold price
  have hm : width m ≤ width m * levels m :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have hl : 0 < width m := by unfold width; omega
  have hw : m ≤ width m := by unfold width; omega
  ring_nf at hm ht ⊢
  omega

end Epoch.Meter
end Rank2.Forest
