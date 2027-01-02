import NR15.Pass.Allowance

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


theorem delay_zero (v : coeff result = 0) : delay J i result = 0 := by simp [delay,v]

theorem delay_le (J : Zone D₀ X) (i : ℕ) (result : Measure.Answer F) :
    delay J i result*M.scale ≤ D₀.fee i := by
  unfold delay
  split
  · rw [zero_mul];omega
  exact J.energy _

theorem ticket_right (v : j < J.top.cut) :
    tickets J idx i j = 2*spare J idx i := by
  simp [tickets,no_spare (idx:=idx) (.inl v),combo,v.not_ge]

theorem ticket_left (v : i < J.top.cut) :
    tickets J idx i j = 2*spare J idx j := by
  simp [tickets,no_spare (idx:=idx) (.inl v),combo,v.not_ge]

theorem ticket_earlier (h : i < J.top.cut) (t : j < J.top.cut) :
    tickets J idx i j = 0 := by rw [ticket_right t,no_spare (.inl h),mul_zero]

theorem ticket_old (v : i < g.hi) (x : Match J g) : spare J idx i = 0 :=
  no_spare (.inl (x.hi ▸ v))

theorem private_cash (v : J.top.cut ≤ i) : privateFee J i = 0 := by
  simp [privateFee,Zone.on,v.not_gt]

theorem credit (m : Match J g) (h : active idx i = false)
    (v : Step g s₀ i j a ref₀ k result) :
    delay J i result*M.scale ≤ privateFee J i + spare J idx i := by
  by_cases u : coeff result = 0
  · rw [delay_zero u,zero_mul];omega
  have w := (Back.hot v u).2
  rw [m.lo] at w
  have p := delay_le J i result
  rcases lt_or_ge i J.top.cut with y|y
  · rw [privateFee,ite_eq_left (show J.on i from ⟨w,y⟩)];omega
  rw [spare,ite_eq_left ⟨y,h⟩];omega

theorem bonus_cash (m : Match J g) (x : active idx i = false) (y : active idx j = false)
    (v : Step g s₀ i j a ref₀ k result) (u : coeff result ≠ 0) (l : g.hi ≤ j) :
    combo J idx i j = D₀.fee i ∧ D₀.fee i = D₀.fee j := by
  have t := v.common u
  rw [m.ink] at t
  rw [m.hi] at l
  exact ⟨ite_eq_left ⟨l.trans v.lt.le,l,x,y,t⟩,fee_eq t⟩

theorem expense (m : Match J g) (x : active idx i = false) (y : active idx j = false)
    (v : Step g s₀ i j a ref₀ k result) :
    delay J i result*M.scale ≤ privateFee J j + combo J idx i j := by
  by_cases u : coeff result = 0
  · rw [delay_zero u,zero_mul];omega
  have p := delay_le J i result
  rcases lt_or_ge j g.hi with l|l
  · have w := (Back.hot v u).1
    have z : J.on j := ⟨m.lo ▸ w,m.hi ▸ l⟩
    have t := v.common u
    rw [m.ink] at t
    rw [privateFee,ite_eq_left z,←fee_eq t];omega
  rw [(bonus_cash m x y v u l).1];omega

theorem genuine_trim (v : Step g s₀ i j a ref₀ k result) (b : g.hi ≤ j) :
    Present R (trim result a) := by
  obtain ⟨l,h,y⟩ := v.nonzero
  refine ⟨l,h,?_⟩
  rw [trim,v.eq,trial,Measure.cut_eq,v.given.level,cap]
  refine Ne.symm (Ne.trans_eq (Ne.symm y) (Eq.symm (ite_eq_left ?_)))
  by_contra u
  obtain ⟨w,r⟩ := max_le_iff.mp (le_of_not_gt u)
  have t : l ∈ g.zone := mem_pane.mpr ⟨h,w,v.top.index h y⟩
  have z := v.given.ready.amax.upper l t r y
  have q := (v.fit.labels (Book.index t) v.little.mem).mp z
  have d := v.fit.heads.low l (Book.index t)
  rw [q,v.little.fixed] at d
  exact (v.top.index h y).not_ge (b.trans d)

theorem empty_charge (m : Match J g) (x : active idx i = false) (y : active idx j = false)
    (v : Step g s₀ i j a ref₀ k result) (l : ¬Present R (secondVal result a (g.val j))) :
    delay J i result*M.scale + payback J idx j ≤ privateFee J i + tickets J idx i j := by
  rw [tickets,payback]
  rcases lt_or_ge j g.hi with u|u
  · have q := credit m x v
    rw [ticket_old u m];omega
  have t : coeff result ≠ 0 := by
    intro e
    rw [secondVal,residue,e,zero_smul,sub_zero] at l
    exact l (genuine_trim v u)
  have h := delay_le J i result
  obtain ⟨z,w⟩ := bonus_cash m x y v t u
  rw [m.hi] at u
  simp only [spare,ite_eq_left (show J.top.cut ≤ i ∧ active idx i = false from ⟨u.trans v.lt.le,x⟩),ite_eq_left (show J.top.cut ≤ j ∧ active idx j = false from ⟨u,y⟩)];omega

end Pass
end NR15.WP
