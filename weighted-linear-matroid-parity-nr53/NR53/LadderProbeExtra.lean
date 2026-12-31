import NR53.LadderOpeningRank
import NR53.RecallTable

/-! The insertion mask is exact. Every omitted matrix coordinate vanishes by the bipartite grading, and each nonzero label uses the normalized ordering. -/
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
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}
variable {p₁' : Pane F} (book : Reserve.Current w.afterHubs p₁' v.L v.order)

include nextLook

theorem probe_extra (i j : Fin n) (β : ℕ) :
    Recall.probe (setup (hopBack x) n β) j.val i.val =
      (w.afterData.B *ᵥ nextLook.guide.vec j) i := by
  have h (a b : Fin n) : edge (contact (hopBack x)).1 a.val b.val = w.afterData.B a b :=
    w.next.root.lit.mat a b
  simp only [Recall.probe,setup,h,nextLook.view.value,nextLook.view.pin,Guide.vec,
    mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  change _ = w.afterData.B i ⬝ᵥ Skew.axis F j -
    _ * (w.afterData.B i ⬝ᵥ Skew.axis F _)
  rw [dot_axis,dot_axis]

include book

theorem inserted_iff (j : Fin n) (β : ℕ) :
    let c := setup (hopBack x) n β
    Recall.inserted c (rankMap c p₁') j.val = true ↔ j ∈ nextLook.guide.needed v.L := by
  change (oldAt (setup (hopBack x) n β).1 j.val && otherUsed p₁' n j.val) = true ↔ _
  rw [Bool.and_eq_true,nextLook.setup_old]
  exact ⟨fun h => (w.need_at nextLook book h.1).mp h.2,
    fun h => ⟨h.1,(w.need_at nextLook book h.1).mpr h⟩⟩

theorem in_width (i j : Fin n) (β : ℕ) (d : Extra nextLook.guide v.L i j) :
    let c := setup (hopBack x) n β
    i.val < Recall.width c (rankMap c p₁') j.val := by
  have l := (Placed.touch w (w.unit_placed i) (w.next_placed nextLook j)
    (by rw [axis_dot];exact d.2)).1
  dsimp only
  rw [Recall.width,ite_eq_left ((w.inserted_iff nextLook book j β).mpr d.1)]
  change i.val < if j.val < x.1.1.1.1.1.2 then n else x.1.1.1.1.1.2
  split
  · exact i.isLt
  next a =>
    have y := mt (w.side_of_row j).mp a
    exact (w.side_of_row i).mp (by rw [l];simp [y])

include g s₀ whole
theorem probe_label (j : Fin n) (β : ℕ) (d : nextLook.guide.active j) :
    let c := setup (hopBack x) n β
    ((rankMap c p₁').2.1 j.val+2,j.val+2) = Recall.tag nextLook.guide v.L v.order j := by
  dsimp only
  rw [w.key_at g s₀ nextLook whole book,rekey,ite_eq_left d]
  rfl

end

/-! After each insertion loop the entry at every target is exactly a minimum over the insertion probes seen so far. -/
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
open Reserve.Recall
variable {j₁ : Fin n} {lb : Recall.Label}
variable {p₁' : Pane F} (book : Reserve.Current w.afterHubs p₁' v.L v.order)

include g s₀ nextLook whole book

theorem extra_step (i j : Fin n) (β : ℕ) (p : Recall.Label → Prop)
    (h : MinOf p (Recall.table (setup (hopBack x) n β)
      (rankMap (setup (hopBack x) n β) p₁') j.val i.val)) :
    let c := setup (hopBack x) n β
    let r := rankMap c p₁'
    MinOf (fun y => p y ∨ Extra nextLook.guide v.L i j ∧
      y = Recall.tag nextLook.guide v.L v.order j)
      (Recall.table c r (j.val+1) i.val) := by
  dsimp only
  rw [Recall.table_step]
  split
  next e =>
    refine h.split ?_
    have u := (w.inserted_iff nextLook book j β).mp
      (by unfold Recall.width at e;split at e <;> first | assumption | omega)
    rw [Recall.candidate,w.probe_extra nextLook]
    split
    next l => exact .inl ⟨rfl,fun _ a => a.1.2 l⟩
    next l =>
      have f := w.probe_label g s₀ nextLook whole book j β u.1
      dsimp only at f
      rw [f]
      exact .inr ⟨⟨⟨u,l⟩,rfl⟩,Nat.succ_pos _,fun _ d => d.2.symm ▸ le_rfl⟩
  next e =>
    apply h.transfer
    exact fun _ => (or_iff_left fun d => e (w.in_width nextLook book i j β d.1)).symm

theorem table_min (i : Fin n) (β : ℕ) :
    let c := setup (hopBack x) n β
    MinOf (Extras nextLook.guide v.L v.order i)
      (Recall.table c (rankMap c p₁') n i.val) := by
  let c := setup (hopBack x) n β
  let r := rankMap c p₁'
  let P := fun (m : ℕ) (y : Recall.Label) =>
    ∃ j : Fin n, j.val < m ∧ Extra nextLook.guide v.L i j ∧
      y = Recall.tag nextLook.guide v.L v.order j
  have h (m : ℕ) (d : m ≤ n) : MinOf (P m) (Recall.table c r m i.val) := by
    induction m with
    | zero => exact .inl ⟨rfl,by simp [P]⟩
    | succ m ih =>
      apply (w.extra_step g s₀ nextLook whole book i ⟨m,d⟩ β (P m)
        (ih (Nat.le_of_succ_le d))).transfer
      intro y
      constructor
      · rintro (⟨j,a,q⟩|q)
        · exact ⟨j,Nat.lt_succ_of_lt a,q⟩
        · exact ⟨_,Nat.lt_succ_self _,q⟩
      rintro ⟨j,a,q⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ a) with l|l
      · exact .inl ⟨j,l,q⟩
      · exact .inr ((show j = ⟨m,d⟩ from Fin.ext l) ▸ q)
  exact (h n le_rfl).transfer fun y => by simp [P,Extras]

end

end Look

end NR53.Front
