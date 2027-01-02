import NR53.LadderTestBudget

/-! Concatenate actual runs. The second and subsequent rank arrays must represent exactly the compacted order returned by the preceding scan. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Front
open Finset Matrix Skew Skew.Hubs Wedge Classical
variable {F : Type} [Field F] {n : ℕ}
  {p s r : Fin n → ℤ} {h h' : Fin n → Pile F} {j : Fin n} {L : Set (Fin n)}
  {a t : ℕ}
variable {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
  {E : R.Resolution} {P : H → FamilyOut F (Fin n)}
  {B : Matrix (Fin n) (Fin n) F} {c : Fin n → F}
variable [DecidableEq F] {x : Cabinet F}
namespace Look
variable (w : Look R x P)
include w
variable {i : Fin n} {y z : Fin n → F}

open Skew.Hubs.EndTime Wedge.Ladder
variable {k : w.guide.Heads} {ρ : Fin n → ℕ} {N : ℕ}
  {Z : Fin n → Finset w.peel.Free} {Q : Finset w.peel.Free}

variable {A A' : Posted F (Fin n)} {l : Fin n} {m : ℕ}

open Skew.Hubs.Delayed
variable {u v : Delayed.Desk F w.peel.Tops (Fin n)}
  {M : Table F w.peel.Tops (Fin n)} {σ : Fin n → ℕ}
variable {V : w.afterHubs.Resolution} (g : Ranked w.guide ρ) (s₀ : w.Timetable ρ Z)
variable {b : ℕ}
open Alarm Reserve
variable {π : Alarm.Plan} {d : Alarm.Record} {q q' : Reserve.Index}
  {τ β : ℕ} {z₀ z₁ : Office F}
variable {s₁ s₂ s₃ : Reserve.Station F}
open Stages Phys Phys.Bands Activity
variable {cmd : Reserve.Action} {b' r₀ : ℕ}
variable {d₁ d₂ d₃ : Ids} {β' : ℕ}
variable {zₐ z_b z_c : Reserve.Queue F} {pₐ : Reserve.Policy F}
  {B₀ : Bins} {Y₀ : Mem Bool} {t₀ : ℕ}
variable {rₐ : Mem ℕ} {lₐ : Fin n}
variable {uₐ u_b : Inbox} {r_b : Mem ℕ}
variable {sₐ s_b : Sides} {cₐ c_b : Bool} {L' : Set (Fin n)}
variable {yₐ y_b y_c : Foyer F} {r' t' a' k' l' : ℕ}
variable {Y₁ Y₂ : Mem Bool} {r_c r_d : Mem ℕ}
variable {r_e : Mem ℕ}
variable {Sₐ : Shifts F} {oₐ : Log F} {gₐ : Front.Book F}
variable {fₐ f_b f_c : Cursor F} {jₐ : Rulebook F}
variable (prep : w.PreparedAt ρ Z rₐ r_b r_e Y₁ r_d Sₐ)
open Skew.Hubs.Guide
variable (nextLook : Look w.peel.hubs (hopBack x) w.peel.parts)
  {zₐ' z_b' z_c' : Delayed.Desk F w.peel.Tops (Fin n)}
  {K J : Finset (Fin n)}
  {C : ℕ}
variable (whole : w.Entire ρ Z n u v b t)
variable {prog : Code F (RankInput F) (Cursor F)} {cost : ℕ}
  (current : w.Computed prog C d ρ Z rₐ r_b Y₁ r_d Sₐ V u v fₐ b t t' a cost)

def VisitCost (prog : Code F (RankInput F) (Cursor F)) (C : ℕ) (ρ : Fin n → ℕ)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (d : Alarm.Record) (cost : ℕ) : Prop :=
  ∃ Z r p base Y old S V u f b k t a, w.PreparedAt ρ Z r p base Y old S ∧
    w.Halved Y ∧ w.Computed prog C d ρ Z r p Y old S V u v f b k t a cost

def Visits {U H : Type} [Fintype U] {D : Family F (Fin n) U} {R : Hubs D H}
    {x : Cabinet F} {P : H → FamilyOut F (Fin n)} (w : Look R x P)
    (prog : Code F (RankInput F) (Cursor F)) (C : ℕ)
    (ρ : Fin n → ℕ) (ds : List Alarm.Record) (cost : ℕ) : Prop :=
  match ds with
  | [] => cost = 0
  | d :: l => ∃ v c t, w.VisitCost prog C ρ v d c ∧ cost = c+t ∧
      (l = [] ∧ t = 0 ∨ ∃ y : Look w.peel.hubs (hopBack x) w.peel.parts,
        Visits y prog C (w.nextOrder y v) l t)
termination_by ds.length

omit w in
theorem visit_arith {c t z m n C i e p y f r : ℕ}
    (g : c + scanUnits n C y ≤ scanUnits n C (n+1+i+15*e+f))
    (l : t ≤ scanUnits n C (z*(n+1)+m+15*p+r+y)) :
    c+t ≤ scanUnits n C (z*(n+1)+(n+1)+(i+m)+15*(e+p)+r+f) := by
  have h := Nat.add_le_add g l
  rw [Nat.add_right_comm c _ t,← units_add] at h
  refine Nat.le_of_add_le_add_right (h.trans ?_)
  rw [← units_add]
  exact units_mono _ _ (by omega)

theorem visits_budget {ds : List Alarm.Record} (s : w.Visits prog C ρ ds cost) :
    cost ≤ scanUnits n C (ds.length*(n+1)+(ds.map Prod.fst).sum+15*bankPairs n x ds.length +
      6*(x.1.1.1.1.1.2+1)*(n+1)+w.scanFund ρ) := by
  induction ds generalizing U H D R x P ρ cost with
  | nil =>
    rw [Visits] at s
    rw [s]
    exact Nat.zero_le _
  | cons d l ih =>
    rw [Visits] at s
    obtain ⟨v,c,t,⟨Z,r,p,base,Y,old,S,V,u,f,b,k,t',a,j,m,q⟩,rfl,h⟩ := s
    simp only [List.length_cons,List.map_cons,List.sum_cons,add_mul,one_mul]
    rcases h with ⟨rfl,rfl⟩|⟨y,h⟩
    · exact (w.last_bill j q).trans (units_mono _ _ (by simp; omega))
    have g := w.scan_bill j y q m
    have r := ih y h
    have z : (hopBack x).1.1.1.1.1.2 = x.1.1.1.1.1.2 := rfl
    rw [z] at r
    rw [bankPairs_step w.positive y.positive]
    exact visit_arith g r

end Look
end NR53.Front
