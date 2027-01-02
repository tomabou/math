import NR15.Pass.Unwind
import NR15.Pass.FastFirst
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.WP
open NR53 NR15.Run NR15.DP Finset
variable {F : Type} [Field F] [DecidableEq F] {I : Type*} {X Y Z : Type}
  {R V S P Q D E H U : Finset ℕ} {A : Columns F}
  {a b c d v w : Col F} {i j k l m n : ℕ} {x y t : F}
  {h u : ℕ} {s r : ℕ → ℕ} {γ χ : ℕ → Bool} {β η : Bool}


open Run.Flow Atlas
variable {B : ℕ} {chan : Channel F Z} {conf : Source.Params} {z z' : Z}
  {p q o : Atlas R V A} {root : ℕ} {r₀ r₁ : Reply F} {L W : List (Action F)}
  {act₀ : Action F} {x₁ x₂ : Head F} {pair : Duo F}
variable {T : Caps} {C : Cut V R A}
variable {mn mx k' i' j' : ℕ} {rows : Rows} {d₀ : Heap} {ref₀ ref₁ : Ref F}
  {v₀ : Vector F} {μ : Span} {sens : Sensor F X} {base : X}

open Line
namespace Pass
open Back (Film idOf ink key anchor active Carries ClearFilm Warm Settings Index Ready Shape reserve)
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Front.Job F)}
  {tariff : Rate (Back.State F X)}
variable {s₂ s₃ s₄ : Front.State F X} {result : Measure.Answer F}
  {ρ₀ : Rate (Front.State F X)} {m₀ m₁ : Msg F} {G₀ G₁ G₂ G₃ : Finset ℕ}
  {stack stack₁ stack₂ : Back.Context F} {u₃ : Y}
variable {via : CacheChan F Z} {z₀ z₁ z₂ : Z × Hub F}
  {mask₀ mask₁ : Caps → Prop} {seat : ℕ → Z × Hub F}
open Front (Book Fit Chief Query Step Sync Advance Order Tree Group Process Sent InClass
  minId upper lower standing childJobs trial jobs give refund ask proc connect repeatJob finish
  endCall nextCall labor allowance advanceSkip)
open Measure (row reverse trim secondVal)

variable {feed : Feed F X Z} {r₂ r₃ : Reply F}
  {fr : Back.Frame F} {b₀ b₁ b₂ : List (Back.Job F)}
  {e₀ e₁ e₂ : Back.State F X} {z₃ z₄ : StageB F X Z × Hub F}
variable {frames frames₁ frames₂ : List (Back.Frame F)}
  {l₃ l₄ : List (Front.Job F)}
variable {act₁ act₂ : Action F} {f₃ f₄ f₅ : Film F} {i₀ i₁ i₂ i₃ k₀ k₁ k₂ k₃ : ℕ}
open Measure (coeff split cut child left)
open Back (fed)
variable {fr₀ fr₁ : Back.Frame F}


namespace Issued
variable (e : Issued J g box w₀ stack G₀ s₀ i j a ref₀ k root L result f₀)
include e

theorem common (v : coeff result ≠ 0) :
    ∃ l ∈ g.zone, g.val j l ≠ 0 := by
  have t := e.step.given.ready
  rw [e.step.eq] at v
  exact ⟨_,t.bmax.1 (t.same (t.main.1.mp v)).2.1⟩

theorem long (v : coeff result ≠ 0) : ¬Short R (g.val j) D₀.cut := by
  obtain ⟨l,y,d⟩ := e.common v
  exact fun t => d (t _ (mem_pane.mp y).1 (e.mat.lo ▸ (mem_pane.mp y).2.1))

theorem possible (x : active w₀.row i = false) (y : active w₀.row j = false)
    (s : Log F) :
    delay J i result*M.scale + levelFee J s j i (g.val j) ≤
      tickets J w₀.row i j + (if coeff result = 0 then 0 else privateFee J j) := by
  by_cases z : coeff result = 0
  · rw [delay_zero z,zero_mul,zero_add,ite_eq_left z,add_zero]
    refine (levelFee_le ..).trans ?_
    rw [extra_symm];exact extra_tickets x y
  rw [levelFee_drop (e.long z),ite_eq_right z,tickets]
  have h := expense e.mat x y e.step
  have w := lift_spare (J:=J) (a₀:=s) x
  have p := lift_spare (J:=J) (a₀:=s) y
  omega

theorem release (v : Retain w₀.row idx) (y : active w₀.row j = false)
    (z : active idx j = true) (b : M.bank o T) (p : Finance J g o T)
    (u : ∀ l ∈ g.zone, g.val j l ≠ 0 → o.key l = o.key (g.tag j)) :
    outstanding J T idx + (if coeff result = 0 then 0 else privateFee J j) ≤
      outstanding J T w₀.row := by
  split
  · rw [add_zero];exact outstanding_mono v
  next h =>
    refine outstanding_one v (e.mat.bound e.earlier.mem) y z ?_
    rcases lt_or_ge j g.hi with r|r
    · obtain ⟨l,c,d⟩ := e.common h
      have t := (u _ c d).symm
      rw [Proofs.real e.mat e.earlier.mem r] at t
      exact Patron.funds b _ (Proofs.head e.mat e.query.little e.sync.fit r) _
        (g.window.sub c) t ((Book.small e.earlier.mem).index (mem_pane.mp c).1 d)
    exact (p _ e.earlier.mem r).1

theorem charged (x : active w₀.row i = false) (y : active w₀.row j = false)
    (z : M.charged T j) :
    delay J i result*M.scale + levelFee J a₀ j i (g.val j) ≤
      tickets J w₀.row i j + outstanding J T w₀.row := by
  apply (e.possible x y _).trans
  refine Nat.add_le_add_left ?_ _
  split
  · omega
  exact single_le_sum (f:=privateFee J) (fun _ _ => Nat.zero_le _)
    (show j ∈ (asleep M w₀.row).filter (M.charged T) from
      mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (e.mat.bound e.earlier.mem),y⟩,z⟩)

theorem rightGate (x : active w₀.row i = false) (y : active w₀.row j = false)
    (l : reverse result = false) (r : Measure.split result = false)
    (z : Present R (secondVal result a (g.val j)))
    (m : f₁ = J.cfg.target (Back.delta (diffOf J s₀ G₀ j result f₀))) :
    prompt J w₀ stack (sign J s₀ i j result G₀) =
      expect J w₀ stack 1 [stepJob s₀ (opening g j) (fed g j) f₁,
        Back.bindAt (fed g j) f₁] (delay J i result) (blank F) := by
  have o : Back.openNode (sign J s₀ i j result G₀) ≠ true := Bool.eq_false_iff.mp r
  rw [e.rightAt x y l,Back.cutRight,ite_eq_right o,ite_eq_left (e.visible.mpr z)]
  simp only [e.track,e.second]
  rw [m];rfl
end Issued

end Pass
end NR15.WP
