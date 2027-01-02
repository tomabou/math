import NR15.Tier.HcRoof
import NR15.Tier.EjSupply
import NR53.HoopoeSupported
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Recovery.Book.Double
open Finset Substitute Substitute.Pool NR53.Recovery.Labels Mid Force
variable {F W : Type} [Field F] [DecidableEq F] {J K : Type*} {s : ℝ}
  {a : Argument F} {z : Region} {u : ℕ}

open Pins
namespace Roof
variable {i : J} {V : Type} [Fintype V] [DecidableEq V]
  {r : Visit F}

open Skew Skew.Hubs Wedge Wedge.Recover Groups
variable {U H : Type} {D : Skew.Family F (Fin (size a)) U} {R : Hubs D H}
  {S : Set H} {π σ : Fin (size a) → ℤ}
  {Q : H → Tagged F (Fin (size a)) (Fin (count a))}
  {T : Finset U} {ref : ℕ → Option z.H}
  {Z : Finset (Fin (size a))} {B : H → Set (Fin (count a))}
  {A : Form F (Fin (size a) → F)} {cost : Fin (count a) → ℤ}


theorem root_page (e : (sheet a).1 = size a)
    (q : ∀ i < size a, (selector a i).1 = 0) : shortPage a = Book.shortPage a := by
  refine Prod.ext rfl ?_
  funext i
  by_cases h : i < (sheet a).1
  · change (refresh a (NR15.Strip.fast (heavy a)) (testRow a)).2 i =
      (refresh a (heavy a).base.answer (testRow a)).2 i
    rw [axis_at h,axis_at h]
    simp [axis,chosen,q i (h.trans_eq e)]
  simp only [shortPage,shortData,Book.shortPage,Book.shortData,data,refresh]
  rw [tab_out _ _ (not_lt.mp h),tab_out _ _ (not_lt.mp h)]

theorem joined (h : Children a R S π σ Q z ref) (t : Wedge.confined R S T) :
    Joined a z ref (targets R T π σ Q) (tips R T) := by
  intro k b q
  obtain ⟨u,h⟩ := h k.val (t _ k.property)
  have e := h b _ _ q
  dsimp only [tips]
  dsimp only at e
  cases m : ref (R.tip k.val).val with
  | none =>
    rw [m] at e
    exact ⟨e.1,Pins.from_shot q e.2 u (fun _ => rfl)⟩
  | some j =>
    rw [m] at e
    exact Serves.mono e (fun y d => Pins.from_shot q d u (fun _ => rfl))

variable [Nonempty (Main Z ↥T)]

open scoped Classical
theorem cabin (v : Crown a R S π σ Z T A Q cost B)
    (h : Capacity a R T z.m z.N 0 (fun _ => 0))
    (m : initial a = z.m) (l : Links (sheet a) z ref) (d : Children a R S π σ Q z ref) :
    Nonempty (Cabin a z ref (Groups.Result Q S Z π σ A cost)) := by
  have p := root_page v.table.dim v.zero
  have j : Pins.Job (shortPage a) (targets R T π σ Q) (tips R T) (heavy a).data
      (count a) (pivot a) (Groups.Result Q S Z π σ A cost) := by rw [p]; exact v.ready
  refine ⟨⟨?_,?_,l.disjoint (r:=NR15.Strip.fast (heavy a)) (b:=testRow a)
    j.toSites.distinct,↥T,_,_,j,?_,joined d v.table.inside⟩⟩
  · refine ⟨?_,?_,h.axes,by rw [v.table.dim];omega,m,h.labels,h.pointer⟩
    · obtain ⟨g,u⟩ := h.full
      rw [u]
      exact ⟨Nat.zero_lt_one,Nat.zero_lt_one,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
        fun _ r => False.elim (Nat.not_lt_zero _ r)⟩
    obtain ⟨g,u⟩ := h.full
    rw [u]
    exact ⟨Nat.zero_le _,Nat.zero_le _,Nat.succ_pos _,Nat.succ_pos _⟩
  · rw [p]
    have u := (v.fit h).shape
    exact ⟨h.pos,h.width.trans (by omega),u.same,u.short,u.rows,
      u.cols.trans (Nat.mul_le_mul_left _ (show z.N ≤ 64*z.N by omega))⟩
  rw [p]
  exact v.budget

end Roof
end NR53.Recovery.Book.Double
