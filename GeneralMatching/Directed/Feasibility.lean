import GeneralMatching.Directed.Main

/-!
付録 A.1、補題 4. 同次の価格方向によって供給目的を増加できないことと
整数フローの存在。証明専用の補助弧の使用量を自然数の整列性により最小にする。
-/
namespace GM.Directed
open WM Finset
open WM.Flow (Changes effect)
open FlowLP (grad cost Balanced)
noncomputable section

def Integral (d : Changes) := ∀ a ∈ d, ∃ k : ℤ, a.2 = (k:ℝ)
def Bounded (d : Changes) (l : Arcs) :=
  ∀ p : ℕ → ℝ, (∀ e ∈ l, p (src e) ≤ p (dst e)) → demand d p ≤ 0

variable {l : Arcs} {d : Changes}

theorem demand_shift (d : Changes) (p : ℕ → ℝ) (a : ℝ) :
    demand d (fun i => p i-a) = demand d p - a * demand d (fun _ => 1) := by
  induction d with
  | nil => simp [demand,effect]
  | cons e d ih =>
    simp only [demand,effect,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]; ring

theorem Bounded.zero (h : Bounded d l) : demand d (fun _ => 1) = 0 := by
  have lo := h (fun _ => 1) (fun _ _ => le_rfl)
  have hi := h (fun _ => (1:ℝ)-2) (fun _ _ => le_rfl)
  rw [demand_shift d (fun _ => 1)] at hi
  linarith

theorem demand_sum (d : Changes) (p : ℕ → ℝ) :
    demand d p = ∑ i : Fin d.length, p (d.get i).1 * (d.get i).2 := by
  rw [← List.sum_ofFn,← Function.comp_def (g:=d.get)
    (f:=fun a : Flow.Change => p a.1*a.2)]
  rw [← List.map_ofFn,List.ofFn_get]
  rfl

namespace Auxiliary

abbrev Edge (d : Changes) := Arc ⊕ Fin d.length
def edges (l : Arcs) (d : Changes) := l.toFinset.disjSum (univ : Finset (Fin d.length))
def tail (d : Changes) (k : Fin d.length → ℤ) : Edge d → ℕ :=
  Sum.elim src (fun i => if 0 ≤ k i then (d.get i).1 else 0)
def head (d : Changes) (k : Fin d.length → ℤ) : Edge d → ℕ :=
  Sum.elim dst (fun i => if 0 ≤ k i then 0 else (d.get i).1)
def fee (d : Changes) : Edge d → ℝ := Sum.elim (fun _ => 0) (fun _ => 1)
def count (x : Edge d → ℕ) := ∑ i, x (Sum.inr i)
def start (d : Changes) (k : Fin d.length → ℤ) : Edge d → ℕ :=
  Sum.elim (fun _ => 0) (fun i => (k i).natAbs)

theorem value (l : Arcs) (d : Changes) (x : Edge d → ℕ) :
    cost (edges l d) x (fee d) = (count x:ℝ) := by
  simp [cost,edges,fee,sum_disjSum,count]

theorem initial (h : Bounded d l) (k : Fin d.length → ℤ)
    (eq : ∀ i, (d.get i).2 = (k i:ℝ)) :
    Balanced (tail d k) (head d k) (edges l d) (demand d) (start d k) := by
  intro z
  rw [cost,edges,sum_disjSum]
  have hz : demand d z = demand d (fun i => z i - z 0) := by rw [demand_shift,h.zero,mul_zero,sub_zero]
  rw [hz,demand_sum]
  simp only [start,tail,head,grad,Sum.elim_inl,Sum.elim_inr,Nat.cast_zero,zero_mul,
    Finset.sum_const_zero,zero_add]
  refine sum_congr rfl fun i _ => ?_
  rw [eq]
  have hn : ((k i).natAbs:ℝ) = |(k i:ℝ)| := by simp
  rw [hn]
  split
  · next hi => rw [abs_of_nonneg (by exact_mod_cast hi)]; ring
  · next hi => rw [abs_of_neg (by exact_mod_cast (lt_of_not_ge hi))]; ring

theorem eliminate (h : Bounded d l) {k : Fin d.length → ℤ} {x : Edge d → ℕ}
    (opt : FlowLP.Optimal (tail d k) (head d k) (edges l d) (demand d) (fee d) x) :
    Bal d l (fun i => x (Sum.inl i)) := by
  obtain ⟨p,hp⟩ := opt.price
  have zero : demand d p ≤ 0 := by
    apply h
    intro i hi
    exact sub_nonpos.mp (hp.le (.inl i) (mem_disjSum.mpr
      (.inl ⟨i,List.mem_toFinset.mpr hi,rfl⟩)))
  have cnt := (value l d x).symm.trans_le ((hp.value opt.bal).trans_le zero)
  have vanish : ∀ i, x (Sum.inr i) = 0 := by
    intro i
    apply Nat.eq_zero_of_le_zero
    have hc : count x ≤ 0 := by exact_mod_cast cnt
    exact (single_le_sum (f:=fun j => x (Sum.inr j)) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hc
  intro z
  have hz := opt.bal z
  rw [cost,edges,sum_disjSum] at hz
  simp only [vanish,Nat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero] at hz
  exact hz

end Auxiliary

open Auxiliary in
theorem Integral.feasible (hd : Integral d) (h : Bounded d l) : ∃ x, Bal d l x := by
  classical
  choose k eq using fun i : Fin d.length => hd _ (List.get_mem d i)
  let valid := Balanced (tail d k) (head d k) (edges l d) (demand d)
  have ex : ∃ n, ∃ x, valid x ∧ count x = n := ⟨_,_,initial h k eq,rfl⟩
  obtain ⟨x,hx,he⟩ := Nat.find_spec ex
  refine ⟨_,eliminate h (k:=k) (x:=x) ⟨hx,?_⟩⟩
  intro y hy
  rw [value,value,he]
  exact Nat.cast_le.mpr (Nat.find_min' ex ⟨y,hy,rfl⟩)

end
end GM.Directed
