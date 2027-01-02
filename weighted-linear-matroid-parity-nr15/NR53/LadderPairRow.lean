import NR53.LadderDetour

/-! Count the ordered pairs in each row of the potential. A column pays for the row side only, even when the array of all axes is much longer. -/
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

def heldCount (ρ : Fin n → ℕ) := ∑ i, #(univ.filter (w.held ρ i))

def coolCost :=
  fanWork x.1.1.1.1.1.2 (univ.filter fun i => w.guide.stage.level i ≠ 2)

def testFund (ρ : Fin n → ℕ) := w.heldCount ρ + 2*w.coolCost

theorem across_limit (e : ∀ j ∈ K, w.dye j = !w.dye i) :
    #K ≤ Reserve.count x.1.1.1.1.1.2 n i.val := by
  rw [Reserve.count]
  split
  · exact (card_le_univ _).trans (by simp)
  next h =>
    have y : w.dye i ≠ true := mt (w.side_of_row i).mp h
    have g : K ⊆ small n x.1.1.1.1.1.2 := fun j d =>
      mem_filter.mpr ⟨mem_univ _,(w.side_of_row j).mp (by rw [e j d];simp [y])⟩
    exact (card_le_card g).trans (by rw [small_card w.state.root.data.bound]; omega)

theorem tested_side (e : w.tested ρ Z v i j) : w.dye j = !w.dye i := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,q⟩ := e
  exact (mem_filter.mp q).2.1.2.2

theorem all_fans :
    fanWork x.1.1.1.1.1.2 (univ : Finset (Fin n)) ≤
      2*(x.1.1.1.1.1.2+1)*(n+1) := by
  have h := full_price (n:=n) x.1.1.1.1.1.2 (fun _ => True)
  simp only [filter_true,small_card w.state.root.data.bound,card_univ,Fintype.card_fin] at h
  exact h.trans (by nlinarith)

theorem testFund_le (ρ : Fin n → ℕ) : w.testFund ρ ≤ 6*(x.1.1.1.1.1.2+1)*(n+1) := by
  have h : w.heldCount ρ ≤ fanWork x.1.1.1.1.1.2 (univ : Finset (Fin n)) :=
    sum_le_sum fun _ _ => w.across_limit fun _ d => (mem_filter.mp d).2.1
  have g : w.coolCost ≤ fanWork x.1.1.1.1.1.2 (univ : Finset (Fin n)) :=
    by unfold coolCost fanWork; exact sum_le_sum_of_subset (filter_subset ..)
  unfold testFund
  nlinarith [w.all_fans]

include g s₀ nextLook whole

theorem test_row (m : Function.Injective ρ) (i : Fin n) :
    #(univ.filter (w.tested ρ Z v i)) +
      #(univ.filter (nextLook.held (w.nextOrder nextLook v) i)) ≤ #(univ.filter (w.held ρ i)) +
        (if w.detour nextLook v.L i then 2*Reserve.count x.1.1.1.1.1.2 n i.val else 0) := by
  let R := univ.filter (w.tested ρ Z v i)
  let S := univ.filter (nextLook.held (w.nextOrder nextLook v) i)
  split
  · have h : #R ≤ Reserve.count x.1.1.1.1.1.2 n i.val :=
      w.across_limit fun _ q => w.tested_side (mem_filter.mp q).2
    have l : #S ≤ Reserve.count x.1.1.1.1.1.2 n i.val :=
      w.across_limit fun _ q => (mem_filter.mp q).2.1
    exact (Nat.add_le_add h l).trans (by omega)
  next d =>
    have k : Disjoint R S := disjoint_left.mpr fun _ e a =>
      (w.test_uses g s₀ nextLook whole m d (mem_filter.mp e).2).2 (mem_filter.mp a).2
    have h : R ∪ S ⊆ univ.filter (w.held ρ i) := by
      intro j l
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rcases mem_union.mp l with e|e
      · exact (w.test_uses g s₀ nextLook whole m d (mem_filter.mp e).2).1
      exact w.held_mono g s₀ nextLook whole d (mem_filter.mp e).2
    exact (card_union_of_disjoint k).symm.le.trans (card_le_card h)

end Look
end NR53.Front
