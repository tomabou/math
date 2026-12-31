import NR53.LadderDetour

/-! The cost index of the scan is bounded by distinct ordered pairs. A post adds its row to the running sum only once even when many ranks and notifications intervene. -/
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

section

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

def testCount (ρ : Fin n → ℕ) (Z : Fin n → Finset w.peel.Free)
    (v : Delayed.Desk F w.peel.Tops (Fin n)) (A : Posted F (Fin n)) :=
  ∑ i ∈ univ.filter A.used, #(univ.filter (w.tested ρ Z v i))

theorem count_mono (f : ∀ i, A.used i → A'.used i) :
    w.testCount ρ Z v A ≤ w.testCount ρ Z v A' :=
  sum_le_sum_of_subset (fun j h => mem_filter.mpr ⟨mem_univ _,f j (mem_filter.mp h).2⟩)

theorem count_issue (f : ∀ i, A.used i → A'.used i) (e : ¬A.used i)
    (y : A'.used i) (h : a ≤ #(univ.filter (w.tested ρ Z v i))) :
    w.testCount ρ Z v A + a ≤ w.testCount ρ Z v A' := by
  have q : insert i (univ.filter A.used) ⊆ univ.filter A'.used :=
    insert_subset (mem_filter.mpr ⟨mem_univ _,y⟩) (fun j h => mem_filter.mpr ⟨mem_univ _,f j (mem_filter.mp h).2⟩)
  have u := sum_le_sum_of_subset (f:=fun i => #(univ.filter (w.tested ρ Z v i))) q
  rw [sum_insert (by simp [e]),Nat.add_comm] at u
  exact (Nat.add_le_add_left h _).trans u

theorem count_interaction (h : N ≤ n) (s : w.Stops ρ Z N u b)
    (r : Delayed.Chain w.afterHubs (w.nextSet ρ Z N) w.fixedOld u zₐ' r')
    (m : w.Interaction (w.nextSet ρ Z N) r_b zₐ' z_b' t' a)
    (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld z_b' v t) :
    w.testCount ρ Z v zₐ'.L + a ≤ w.testCount ρ Z v z_b'.L := by
  have y := Interaction.chain w m
  have f : ∀ j, zₐ'.L.used j → z_b'.L.used j := fun _ b => (y.kept b).1
  cases m with
  | skip => exact le_rfl
  | ring => exact w.count_mono f
  | @issue z m i e g l d =>
    refine w.count_issue f g ((l i).mpr (.inl rfl)) (card_le_card ?_)
    intro j b
    exact mem_filter.mpr ⟨mem_univ _,_,_,_,_,_,_,h,s,r.trans e,q,fun p =>
      g (r.kept p).1,(l i).mpr (.inl rfl),b⟩

theorem count_process (h : N ≤ n) (s : w.Stops ρ Z N u b)
    (r : Delayed.Chain w.afterHubs (w.nextSet ρ Z N) w.fixedOld u zₐ' r')
    (m : w.Process (w.nextSet ρ Z N) r_b zₐ' z_b' t' a)
    (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld z_b' v t) :
    w.testCount ρ Z v zₐ'.L + a ≤ w.testCount ρ Z v z_b'.L := by
  induction m generalizing r' with
  | stop => exact le_rfl
  | step c d ih =>
    have a := w.count_interaction h s r c
      (((Process.chain w d).mono (Set.subset_univ _)).trans q)
    rw [← add_assoc]
    exact (Nat.add_le_add_right a _).trans (ih (r.trans (Interaction.chain w c)) q)

end

/-! Lift the per-bin count through the outer loop, including the last release. The bound is the number of distinct pairs in the trace. -/
section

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

namespace Passage
variable (hist : w.Passage d β ρ Z V rₐ r_b jₐ N u fₐ b t a)
include hist

theorem stopped (l : N ≤ n) : w.Stops ρ Z N u b := by
  induction hist with
  | init => exact .zero
  | @next N b k t l' a m u v z z' e f r ih =>
    have h : N < n := l
    have g := r.history
    rw [nextSet,ite_eq_left h] at g
    exact (ih e).next (Process.chain w g) (Process.done w g)

theorem pair_count (q : Delayed.Chain w.afterHubs Set.univ w.fixedOld u v t') :
    a ≤ w.testCount ρ Z v u.L := by
  induction hist generalizing t' with
  | init => exact Nat.zero_le _
  | @next N b k t l a m u v' z z' e f r ih =>
    have h := w.count_process e (Passage.stopped w f e) .nil r.history q
    have u₀ := ih (((Process.chain w r.history).mono (Set.subset_univ _)).trans q)
    exact (Nat.add_le_add_right u₀ _).trans h

theorem total_pairs :
    a ≤ ∑ i, #(univ.filter (w.tested ρ Z u i)) :=
  (Passage.pair_count w hist .nil).trans (sum_le_sum_of_subset (filter_subset ..))

end Passage

end

end Look

end NR53.Front
