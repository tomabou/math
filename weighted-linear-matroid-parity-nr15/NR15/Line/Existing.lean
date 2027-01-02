import NR15.Line.Visit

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

open Back
namespace Line
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}

namespace Visit
variable (vs : Visit J g box s₀ f₁ b i j k w₀ root L)
include vs
theorem anchored (h₀ : Lab J g chan box tariff) (z : active w₀.row k = true)
    (deck : Deck F) (l : List (Job F)) :
    Excursion J g chan box tariff s₀ f₁ b i j k w₀ root L deck l := by
  obtain ⟨_,x,y,c,s⟩ := vs.atPoint.dir.kept k z
  have v : ¬Back.same J.cfg.tall w₀.row (anchor w₀.row k) f₁ :=
    fun u => Bool.false_ne_true (vs.new.symm.trans (muted_iff.mpr ⟨z,u⟩))
  have eq := vs.link.trans y
  have ee : extraAt J box w₀ (anchor w₀.row k) f₁ =
      liftFee J (box.log w₀.base) (idOf f₁) := extra_old s.no_charge
  unfold Excursion
  rw [go,ite_eq_left z]
  rcases h₀.compare vs.atPoint (Signal.saved s vs.pending) x vs.member deck l
    with ⟨w,m,t,r⟩|⟨q,m,t,r⟩
  · have g₁ := (r.motion i).next
    refine .inl ⟨w,m,t,r.ready,r.saved,(g₁.link eq).trans r.tied,fun _ _ => r.motion _,?_⟩
    intro o T g₂ f u d a₁
    obtain ⟨f₁,a⟩ := r.paid _ _ g₂ f u d (s.defer (g₁.trans g₂) u.1) a₁
      (fun p => (p s.live).elim)
    rw [ee,margin_other v] at a
    exact ⟨f₁,by omega⟩
  refine .inr ⟨q,m,c,t,r.next,(s.agree.later r.next).as (r.next.link eq.symm),?_⟩
  intro o T g₁ f u d y
  have a := r.price _ _ g₁ f u (s.defer (r.next.trans g₁) u.1) y
    (Award.smaller d (vs.lower h₀.mat))
  have z' := frozen_le J T w₀.row (j+1)
  rw [ee] at a;omega

theorem initial (m : Match J g) : J.cfg.initial k ≤ g.weight k := by
  have x := m.shape.old vs.chief.mem vs.early
  unfold Settings.initial Settings.width
  rw [m.shape.panel x];split <;> first | exact Nat.zero_le _ | exact le_rfl

theorem ready (m : Match J g) (p : 0 < J.cfg.initial k) :
    ∃ l ∈ g.zone, g.val k l ≠ 0 := by
  have e := g.ending _ vs.chief.mem (vs.chief.original vs.sync.fit)
  have t : 0 < (g.file k).2 := by
    rw [Settings.initial,m.shape.equal k vs.real vs.early] at p
    split at p <;> omega
  obtain ⟨h,r⟩ := e.1 t
  exact ⟨_,h,r⟩

theorem charge (m : Match J g) (p : 0 < J.cfg.initial k → M.charged T k) :
    J.cfg.initial k ≤ spot J T k := by
  rcases (Nat.zero_le (J.cfg.initial k)).eq_or_lt with z|z
  · rw [←z];exact Nat.zero_le _
  rw [spot,ite_eq_left (p z),←m.coin,Front.coin]
  exact (vs.initial m).trans (Nat.le_add_left ..)

theorem cost (m : Match J g) (p : 0 < J.cfg.initial k → M.charged T k) :
    reportAt J box w₀ k (J.cfg.initial k) (g.val k) f₁ + 32*M.scale ≤
      liftFee J (box.log w₀.base) (idOf f₁) + reserveFee J T k := by
  have l : k < J.top.cut := m.hi ▸ vs.early
  have t := (levelFee_le J (box.log w₀.base) k (idOf f₁) (g.val k)).trans_eq
    (extra_old (.inl l))
  have y := vs.charge m p
  unfold reportAt reserveFee;omega
end Visit

end Line
end NR15.WP
