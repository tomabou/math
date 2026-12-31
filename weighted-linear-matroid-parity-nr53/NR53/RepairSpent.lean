import NR53.RealTrace
import NR53.RepairTick
import NR53.PrefixPrices

/-! The full path length of a leaf is measured from live frames only. The formula does not require any extra cache invariant. Whenever prefix sums are present the stored total agrees. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Repair
open Matrix Finset Skew Skew.Hubs Front Wedge Classical
variable {F U H : Type} [Field F] {n : ℕ} [Fintype U]
  {B : Family F (Fin n) U} {A : Hubs B H} {P₀ : H → FamilyOut F (Fin n)}
  {d P Q : Fin n → ℤ} {t u α : ℤ} {K M D : Matrix (Fin n) (Fin n) F}
  {x : Fin n → F} [DecidableEq F] {z z' : Cabinet F}

def length (h : Pile F) := h.1 + ∑ k ∈ range h.2.1, (h.2.2 k).1

theorem length_eq {h g : Pile F} (e : Pile.Same h g) : length h = length g := by
  rw [length,length,e.len,← e.height]
  congr 1
  exact sum_congr rfl fun k u => by rw [e.cells k (mem_range.mp u)]

theorem length_pop {h : Pile F} (l : 0 < h.2.1) :
    length h = h.1 + length (Pile.pop h) := by
  have e : ∑ k ∈ range h.2.1, (h.2.2 k).1 =
      ∑ k ∈ range (h.2.1-1), (h.2.2 k).1 + (h.2.2 (h.2.1-1)).1 := by
    rw [← sum_range_succ,Nat.sub_add_cancel l]
  rw [length,e,add_comm _ (h.2.2 (h.2.1-1)).1]
  rfl

theorem length_add (h : Pile F) (t j : ℕ) (v : F) (b : Data F) (i : ℕ) :
    length (Pile.add h t j v b i) = t + length h := by
  rw [length_pop (by exact Nat.succ_pos _),← length_eq (Pile.previous h t j v b i)]
  rfl

theorem length_resize (h : Pile F) (a : ℕ) : length (Pile.resize h a) + h.1 =
    length h + a := by
  simp only [length,Pile.resize];omega

/-! Leafwise measure on the executed stack. Releasing zero-length frames does not spend any of its budget. -/
section
open Phys Phys.Recording
variable {E : A.Resolution} (g : Guide E) {i : Fin n}

theorem pop_length (w : Look A z P₀) (i : Fin n) :
    length (piles n (hopBack z) i) = length (w.stored i) := by
  rw [StepView.newpile w,Peel.pile]
  split
  next m =>
    have b : 0 < (w.stored i).2.1 := ((w.peel.valid _).popped m).points.exists_at i rfl
    rw [length_pop b,(StepView.released w i m).1,zero_add]
  · rfl

/-! During a positive interval only one of the leaf price and the total branch length can increase. This includes the case of an old pivot reused without allocating a fresh frame. -/
theorem shift_in (i : Fin n) (h : Fin n → Pile F) (u : ℕ) :
    |shift g i h u| ≤ (u:ℤ) := by
  unfold shift Guide.velocity
  split_ifs <;> simp

theorem motion (i : Fin n) (y : Data F) (h : Fin n → Pile F) (u : ℕ) :
    |shift g i h u| + (length (Save.record g y h u i):ℤ) ≤ length (h i) + (u:ℤ) := by
  rw [Save.record]
  have a := shift_in g i h u
  by_cases c : Save.Fused g (g.toHead i)
  · rw [ite_eq_left c]
    have b := length_resize (h i) (longer (h i).1 u)
    by_cases e : (h i).1 = 0
    · simp only [longer,e,↓reduceIte] at b ⊢;omega
    · rw [shift,ite_eq_right (fun z => e z.1),abs_zero]
      simp only [longer,ite_eq_right e] at b ⊢;omega
  · rw [ite_eq_right c,Save.update]
    split
    next m =>
      have r : newFrame g i := ⟨m,c⟩
      rw [shift,ite_eq_right (fun z => z.2 r),abs_zero,length_add];omega
    split
    · have := length_resize (h i) ((h i).1-u);omega
    · omega

theorem rests (v : E.dark (A.ofAxis i)) (y : Data F)
    (h : Fin n → Pile F) (u : ℕ) :
    shift g i h u = 0 ∧ Save.record g y h u i = h i := by
  have z := (g.cold i).mpr v
  have e : ¬Save.Fused g (g.toHead i) :=
    fun m => by have a := (g.stage.common i).symm.trans m.1;omega
  simp [shift,Guide.velocity,g.still v,v,Save.record,e,Save.update,z]

/-! The change of an actual physical leaf price has bounded absolute value even if its sign changes. Quiet components use no time budget at all. -/
def Spent (i : Fin n) (z z' : Cabinet F) (a : ℤ) :=
  |leafPrice n z' i - leafPrice n z i| + (length (piles n z' i):ℤ) ≤
    length (piles n z i) + a

theorem Spent.trans {z'' : Cabinet F} (v : Spent i z z' t) (e : Spent i z' z'' u) :
    Spent i z z'' (t+u) := by
  have := abs_sub_le (leafPrice n z'' i) (leafPrice n z' i) (leafPrice n z i)
  unfold Spent at *
  omega

theorem tick_spent (w : Look A z P₀) (i : Fin n) : Spent i z (hopBack z) (elapsed z) := by
  rw [Spent,pop_length w,StepView.quote w,add_sub_cancel_left]
  exact motion _ _ _ _ _

theorem quiet_spent (w : Look A z P₀) (v : w.res.dark (A.ofAxis i)) :
    Spent i z (hopBack z) 0 := by
  obtain ⟨a,b⟩ := rests w.guide (i := i) v z.1.1.1.1 (piles n z) (elapsed z)
  rw [Spent,pop_length w,StepView.quote w,Look.stored,b,a]
  simp

end

end NR53.Repair
