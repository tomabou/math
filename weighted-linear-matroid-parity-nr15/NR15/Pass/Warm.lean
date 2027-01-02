import NR15.Pass.Fuel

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


def Drift (J : Zone D₀ X) (P : Caps → Prop) (G U : Finset ℕ) (k c : ℕ) :=
  G ⊆ U ∧ ∀ T, P T → k*M.scale + reserveHot J T U ≤ reserveHot J T G + c

theorem Drift.zero (J : Zone D₀ X) (P : Caps → Prop) (G : Finset ℕ) :
    Drift J P G G 0 0 := ⟨Subset.refl _,fun _ _ => by simp⟩

theorem Drift.weaken (e : Drift J mask₀ G₀ G₁ k m)
    (a : ∀ T, mask₁ T → mask₀ T) (b : m ≤ n) :
    Drift J mask₁ G₀ G₁ k n :=
  ⟨e.1,fun T y => (e.2 _ (a T y)).trans (Nat.add_le_add_left b _)⟩

theorem Drift.plus (e : Drift J mask₀ G₀ G₁ i m)
    (h : Drift J mask₀ G₁ G₂ j n) : Drift J mask₀ G₀ G₂ (i+j) (m+n) := by
  refine ⟨e.1.trans h.1,fun T v => ?_⟩
  have a := e.2 T v
  have b := h.2 T v
  rw [add_mul];omega

theorem Drift.localFee (e : Drift J mask₀ G₀ G₁ i m) (k) :
    Drift J mask₀ G₀ G₁ (k+i) (k*M.scale+m) := by
  refine ⟨e.1,fun T v => ?_⟩
  have a := e.2 T v
  rw [add_mul];omega

theorem heated (v : Match J g) (f : Fit g s₀) (h : i ∈ g.domain)
    (x : i ∈ G₀) : Warm g i
      (Back.load J.cfg (warmTable J G₀) (Front.atId s₀ i)) := by
  have t : Front.atId s₀ i = (g.file i).1 := by rw [Front.atId,f.table]
  rw [t,Back.load,g.code i h,J.high,←v.hi]
  split
  next y =>
    refine ⟨g.code i h,rfl,rfl,fun z => ?_⟩
    have q := (g.genuine i h y).1
    have e : Data (warmTable J G₀ i) (g.val i) := by
      rw [warmTable,ite_eq_left x,(g.genuine i h y).2.2.2]
      exact J.cols i q (v.lo ▸ z) (v.hi ▸ y)
    exact Back.show_data e (g.mono _ h).1 (g.below _ h)
  next y =>
    exact ⟨g.code i h,rfl,rfl,fun _ => v.ready.shown i h (not_lt.mp y)⟩

def Told (J : Zone D₀ X) (G : Finset ℕ) (i : ℕ) := J.on i → i ∈ G

theorem Told.more (e : Told J G₀ i) (x : G₀ ⊆ G₁) : Told J G₁ i :=
  fun h => x (e h)

theorem Told.hot (e : Told J G₀ i) (v : Match J g) (f : Fit g s₀) (h : i ∈ g.domain) :
    Warm g i (Back.load J.cfg (warmTable J G₀) (Front.atId s₀ i)) := by
  by_cases t : J.on i
  · exact heated v f h (e t)
  have y : Front.atId s₀ i = (g.file i).1 := by rw [Front.atId,f.table]
  rw [y,Back.load,g.code i h,J.high,←v.hi]
  split
  next w =>
    exact ⟨g.code i h,rfl,rfl,fun z => (t ⟨v.lo ▸ z,v.hi ▸ w⟩).elim⟩
  next w => exact ⟨g.code i h,rfl,rfl,fun _ => v.ready.shown i h (not_lt.mp w)⟩

end Pass
end NR15.WP
