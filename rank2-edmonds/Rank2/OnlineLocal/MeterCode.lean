import Rank2.Internal.SeatPotential
import Rank2.OnlineLocal.Compose

/-! A source lower bound independent of the enumeration order of
the forest nodes. The potential uses no scalar register, hence has
zero scalar peak for every instrumentation. -/
set_option autoImplicit false
namespace Rank2.OnlineLocal.Layers
open Local.History.Meter Forest
variable {m p n : ℕ} {I K : Type} [Field K] [DecidableEq K] {W : Wire}

def floor (r : Run ℕ) (n : ℕ) := n ≤ r.work ∧ r.peak = 0

theorem list_floor (h : K → ℕ) (x : W K) (f : I → Code W Index) (l : List I)
    (hf : ∀ i, floor ((f i).run h x) n) :
    floor ((totalList f l).run h x) (l.length*n+l.length+1) := by
  induction l with
  | nil => simp [floor,totalList,Code.run,Run.step]
  | cons i l ih =>
    obtain ⟨hi,hp⟩ := hf i
    obtain ⟨hl,hq⟩ := ih
    rw [totalList,List.length_cons,Nat.succ_mul]
    simp only [floor,Code.run,Run.bind,Run.step,hp,hq,max_self,and_true]
    omega

theorem sum_floor [Fintype I] (h : K → ℕ) (x : W K) (f : I → Code W Index)
    (hf : ∀ i, floor ((f i).run h x) n) :
    floor ((total f).run h x) (Fintype.card I*n+Fintype.card I+1) := by
  have ht := list_floor h x f Finset.univ.toList hf
  rw [Finset.length_toList,Finset.card_univ] at ht
  exact ht

theorem count_floor [Fintype I] (h : K → ℕ) (x : W K) (a : I → Bool) :
    floor ((tally a).run h x) (Fintype.card I+1) := by
  have ht := sum_floor (n:=0) h x
    (fun i => Code.cond (.flag (a i)) (.number 1) (.number 0)) (by
      intro i;cases a i <;> exact ⟨Nat.zero_le _,rfl⟩)
  rw [Nat.mul_zero,Nat.zero_add] at ht
  exact ht

theorem log_peak (h : K → ℕ) (x : ℕ) (k : ℕ) :
    ((logarithm k).run h x).peak = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [logarithm,Code.run]
    simp only [Run.bind_peak,Code.run,Run.pure,Run.step]
    split <;> simp [ih]

theorem single_floor (h : K → ℕ) (x : W K) (a : Support m) :
    floor ((one a).run h x) m := by
  obtain ⟨ht,hp⟩ := count_floor h x a
  rw [Fintype.card_fin] at ht
  have hw (z : ℕ) : ((weigh a).run h z).peak = 0 :=
    (sum_floor (W:=Index) (n:=0) h z
      (fun i => Code.cond (.flag (a i)) .arg (.number 0)) (by
        intro i;cases a i <;> exact ⟨Nat.zero_le _,rfl⟩)).2
  simp only [floor,one,Code.run,Run.bind,hp,hw,log_peak,max_self,and_true]
  omega

theorem potential_floor (h : K → ℕ) (x : W K) (Y : Memory m p) :
    floor ((potential Y).run h x) (m+Fintype.card Y.nodes*m+1) := by
  have ha := count_floor h x Y.forest.active
  have hb := count_floor h x Y.frozen
  have hc := count_floor h x Y.forest.selected
  have hd := sum_floor (n:=0) h x (fun _ : Y.nodes => Code.number 1)
    (fun _ => ⟨Nat.zero_le _,rfl⟩)
  have he := sum_floor h x (fun i => one (Y.forest.set i))
    (fun i => single_floor h x (Y.forest.set i))
  rw [Fintype.card_fin] at ha
  have h₀ := ha.1
  have h₁ := he.1
  simp only [floor,potential,primary,twice,missing,layers,trees,Code.run,Run.bind,Run.step,
    ha.2,hb.2,hc.2,hd.2,he.2,max_self,and_true]
  omega

theorem potential_val (h : K → ℕ) (x : W K) (Y : Memory m p) :
    ((potential Y).run h x).val = Y.potential := by
  rw [(Code.run_same _ h (height none) x).1]
  exact (potential_ok none x Y).run.1

end Rank2.OnlineLocal.Layers
