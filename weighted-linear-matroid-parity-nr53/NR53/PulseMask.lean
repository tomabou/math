import NR53.EchoRising
import NR53.EchoPredict
import NR53.EchoCharge
import NR53.WirePaid

/-! A nonzero correction preserves both side and exact price. Mark every possible site using only old hub pointers and scalar comparisons. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
namespace NR53.Front.Pulse
open EchoCheck Wires
open Finset Matrix Skew Skew.Hubs
variable {F U H : Type} [Field F] [DecidableEq F] [Fintype U] {n : ℕ}
  {D : Family F (Fin n) U} {R : Hubs D H} {E : R.Resolution} {g : Guide E}
  {x : Data F} {a : Desk F} {i j : Fin n} {z : MapData F} {k : H}
open Stages Skew.Hubs.Echo
variable {b : Stage (Fin n)} {w : Mem (Bool × ℤ)} {f : Fin n → F}
variable {y : Drive F} {t a m : ℕ} {u : Mem F}
variable {A : (startHubs R y).Resolution} {v : Guide A} {q : Mem ℕ}

def tied (y : Drive F) (w : Motion) (i : ℕ) :=
  let j := y.1.1.2.1 i
  (w i).1 && decide (j ≠ i) && decide (y.1.2 j = y.1.2 i) &&
    (decide (j < y.1.1.1.2) == decide (i < y.1.1.1.2))

def mask (y : Drive F) (w : Motion) :=
  tab 1 y.1.1.1.1 (fun i => if tied y w i then 0 else 1)

def Tie (y : Drive F) (b : Stage (Fin n)) (i : Fin n) :=
  b.level i = 2 ∧ b.pin i ≠ i ∧ y.1.2 (b.pin i).val = y.1.2 i.val ∧
    side (small n y.1.1.1.2) (b.pin i) = side (small n y.1.1.1.2) i

def Allowed (y : Drive F) (b : Stage (Fin n)) (f : Fin n → F) :=
  ∀ i, f i ≠ 0 → Tie y b i

variable (d : OnRoot R y) (s : Speeds w b) (r : Arrives b (startHubs R y))
include d s r

omit s in
theorem hub_at (i : Fin n) : y.1.1.2.1 i.val = (b.pin i).val :=
  (d.data.hub i).trans (congrArg Fin.val (r.was i).symm)

theorem tie_iff (i : Fin n) : mask y w i.val = 0 ↔ Tie y b i := by
  have h : i.val < y.1.1.1.1 := i.isLt.trans_eq d.data.length.symm
  rw [mask,tab_in _ _ h]
  simp only [tied,Bool.and_eq_true,s.hot,hub_at d r,ne_eq,Fin.val_inj,
    decide_eq_true_eq,beq_iff_eq,Tie,side,small_mem]
  split <;> simp_all only [one_ne_zero] <;> tauto

theorem lawful (e : v.stage = b) : Allowed y b v.coeff := by
  intro i u
  have a := Echo.nonzero v i u
  refine ⟨e ▸ a.1,e ▸ a.2,?_,(aligned d s r).columns e.symm i u⟩
  apply v.parallel d.scene.grade neg_neg d.scene.mono i
  rw [← e,← Echo.line_eq,Echo.line]
  simpa [axis,a.2] using u

omit d s r in
theorem Allowed.out (h : Allowed y b f) (i k : Fin n)
    (q : y.1.1.1.2 ≤ i.val) (p : Echo.line b f i k ≠ 0) : y.1.1.1.2 ≤ k.val := by
  by_cases e : k = i
  · exact e.symm ▸ q
  by_cases t : f i = 0
  · exact (p (by simp [Echo.line,t,axis,e])).elim
  by_cases a : k = b.pin i
  · have l := (h i t).2.2.2
    rw [a]
    simpa [side,not_lt.mpr q] using l
  exact (p (by simp [Echo.line,axis,e,a])).elim

omit s r in
theorem upper (h : Allowed y b f) (qi : y.1.1.1.2 ≤ i.val) (qj : y.1.1.1.2 ≤ j.val) :
    Echo.line b f i ⬝ᵥ (trimmed D y.1.2).B *ᵥ Echo.line b f j = 0 := by
  refine (compare_form (B:=(0 : Matrix (Fin n) (Fin n) F)) ?_).trans (by simp)
  intro k l a c
  rw [trim_at,← d.data.mat,edge,ite_eq_right (not_lt.mpr (h.out _ _ qi a)),
    ite_eq_right (not_lt.mpr (h.out _ _ qj c))]
  split <;> rfl
end NR53.Front.Pulse
