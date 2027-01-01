import FastLDMI.Arms.TJ.Shield.Project

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Arms.TJ
open Polar Dag TF
noncomputable section
namespace Shield

variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
    {d : Axis V} {h m : V → V} {B : Matrix V V K} {A H : Site V K}
    {s t D : Finset V} {g f x y r : V → K} {i j : V}
    {k n q c : ℕ} {F : TF.Book V K n} {p : Fin n} {E : TF.Engine V K}
    {G : TF.Book V K n} {e : Fin n} {Q : V → ℤ} {a : K}
    {u : ℕ → Bool}

variable {I : Type} [Fintype I] [LinearOrder I] {C : Board I K}
    {L A J U : Finset I} {φ ψ : I → I} {v : I → V → K} {d : I → Finset V}
    {l r : List (Label I K)} {w t : Label I K} {ρ η : I → K}
    {F : TF.Book V K l.length} {p : Fin l.length} {y : Cull.Reply I K}

variable [DecidableEq K] {x y : Term I K}

/-- Compare one pair of terms. A shape mismatch returns immediately.
No recovery stack and no set of indices is compared. -/
def sameTerm : Term I K → Term I K → Measured Bool
  | .read i,.read j => ⟨decide (i = j),steps [.read,.jump,.read,.jump,.read,.read,.jump,.write]⟩
  | .mix a x b y,.mix c u d v =>
    let p := sameTerm x u
    let q := sameTerm y v
    ⟨decide (a = c) && p.result && decide (b = d) && q.result,
      p.time+q.time+steps [
        .read,.jump,.read,.jump,.read,.read,.jump,.read,.read,.jump,
        .read,.read,.read,.read,.jump,.read,.read,.read,.read,.jump]⟩
  | _,_ => ⟨false,steps [.read,.jump,.read,.jump,.write]⟩

theorem sameTerm_spec (x z : Term I K) :
    ((sameTerm x z).result = true ↔ x = z) ∧ (sameTerm x z).time ≤ 20*x.size := by
  induction x generalizing z with
  | read => cases z <;> simp [sameTerm,Term.size,steps]
  | mix a x b y ix iy =>
    cases z with
    | read => simp [sameTerm,Term.size,steps];omega
    | mix c u d v =>
      obtain ⟨h,g⟩ := ix u
      obtain ⟨m,l⟩ := iy v
      simp only [sameTerm,Bool.and_eq_true,decide_eq_true_eq,h,m,Term.mix.injEq,and_assoc,
        iff_self,true_and,Term.size]
      change _+20 ≤ _
      omega

def contains (x : Term I K) : List (Label I K) → Measured Bool
  | [] => ⟨false,steps [.read,.jump,.write]⟩
  | w::r =>
    let a := sameTerm x w.2.f
    let b := contains x r
    ⟨a.result || b.result,a.time+b.time+
      steps [.read,.jump,.read,.read,.read,.jump,.read,.jump,.read,.write]⟩

theorem contains_spec (x : Term I K) (r : List (Label I K)) :
    ((contains x r).result = true ↔ Found r x) ∧
      (contains x r).time ≤ 30*(x.size+1)*r.length+3 := by
  induction r with
  | nil => exact ⟨by simp [contains,Found],by simp [contains,steps]⟩
  | cons w r ih =>
    obtain ⟨a,b⟩ := sameTerm_spec x w.2.f
    refine ⟨?_,?_⟩
    · rw [contains]
      dsimp only
      rw [Bool.or_eq_true,a,ih.1,eq_comm (a:=x)]
      simp [Found]
    change (sameTerm x w.2.f).time + (contains x r).time + 10 ≤ _
    rw [List.length_cons,Nat.mul_add,Nat.mul_one]
    omega

end Shield

end
end FastLDMI.Arms.TJ
