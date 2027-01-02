import NR15.Pass.Warm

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


theorem fit_lo (f : Fit g s₀) : Front.first s₀ = g.lo := by rw [Front.first,f.mode];rfl
theorem fit_hi (f : Fit g s₀) : Front.limit s₀ = g.hi := by rw [Front.limit,f.mode];rfl

theorem Cache.warm (e : Cache J chan via) (v : Match J g) (f : Fit g s₀)
    (h : i ∈ g.domain) (z : Z × Hub F) (G : Finset ℕ)
    (t : ∀ T, mask₀ T → i < g.hi → M.charged T i) :
    ∃ U k, Sent via (pairAt G z) (Front.warm s₀ i) (pairAt U z) k ∧
      Drift J mask₀ G U k 0 ∧ Told J U i := by
  rw [Front.warm,fit_lo f,fit_hi f]
  split
  next a =>
    split
    next r =>
      have w : J.on i := ⟨v.lo ▸ a,v.hi ▸ r⟩
      have y : Front.atId s₀ i = (g.file i).1 := by rw [Front.atId,f.table]
      refine ⟨insert i G,openOne J G i,Sent.send rfl ?_,
        ⟨subset_insert ..,fun T u => ?_⟩,fun _ => mem_insert_self _ _⟩
      · rw [y]
        exact e.fill w (g.genuine i h r).1 (g.code i h) (congrFun v.ink i)
      rw [add_zero];exact reserve_one w (v.bound h) (t T u r)
    next r =>
      exact ⟨G,0,Sent.blank _ _,.zero ..,fun y => (r (v.hi.symm ▸ y.2)).elim⟩
  next a => exact ⟨G,0,Sent.blank _ _,.zero ..,fun y => (a (v.lo.symm ▸ y.1)).elim⟩

theorem Cache.notice (e : Cache J chan via) (v : Match J g) (r : Step g s₀ i j a ref₀ k result)
    (z : Z × Hub F) (G : Finset ℕ)
    (t : ∀ T, mask₀ T → Measure.coeff result ≠ 0 → j < g.hi → M.charged T j) :
    ∃ U k, Sent via (pairAt G z) (Front.notice s₀ j result) (pairAt U z) k ∧
      Drift J mask₀ G U k 0 ∧ (Measure.coeff result ≠ 0 → Told J U j) := by
  rw [Front.notice]
  split
  next h => exact ⟨G,0,Sent.blank _ _,.zero ..,fun y => (y h).elim⟩
  next h =>
    obtain ⟨U,k,x,y,w⟩ := e.warm v r.fit r.little.mem z G (fun T u => t T u h)
    exact ⟨U,k,x,y,fun _ => w⟩

theorem op_aug (v : Shape F) (m : Msg F) : op (Back.augment m v) = op m := rfl
theorem op_store (J : Zone D₀ X) (G : Finset ℕ) (m : Msg F) :
    op (storeAt J G m) = op m := by unfold storeAt;split <;> rfl
theorem real_store (J : Zone D₀ X) (G : Finset ℕ) (m : Msg F) :
    real (storeAt J G m) = real m := by rw [real,op_store];rfl
theorem Cache.mask (e : Cache J chan via) (h : Front.Mask chan seat) (G : Finset ℕ)
    (r : op m₀ ≠ 8) (u : real m₀ = true) :
    via (pairAt G (seat (k+1))) [m₀] (pairAt G (seat (advanceSkip (k+1) m₀))) 0 := by
  apply e.move r u
  have t := h.pass k (storeAt J G m₀) (by rw [real_store,u])
  simp only [advanceSkip,op_store] at t ⊢;exact t

end Pass
end NR15.WP
