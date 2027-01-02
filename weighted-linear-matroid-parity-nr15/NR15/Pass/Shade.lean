import NR15.Pass.Request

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


def Shade (J : Zone D₀ X) (g : Book R V A sens) (via : CacheChan F Z)
    (ρ : Rate (Front.State F X)) (seat : ℕ → Z × Hub F)
    (s : Front.State F X) (l : List (Front.Job F)) (i : ℕ)
    (t : Front.State F X) (r : List (Front.Job F)) (j : ℕ)
    (P : Caps → Prop) (k : ℕ) :=
  ∀ G, ∃ U n, Process sens ρ via s l (pairAt G (seat i)) t r (pairAt U (seat j)) n ∧
    Drift J P G U n k

structure Curtain (J : Zone D₀ X) (g : Book R V A sens)
    (chan : Channel F Z) (via : CacheChan F Z) (seat : ℕ → Z × Hub F) : Prop where
  mat : Match J g
  cache : Cache J chan via
  mask : Front.Mask chan seat

theorem Shade.weaken (v : Shade J g via ρ₀ seat s₀ l₀ i s₁ l₁ j mask₀ m)
    (x : ∀ T, mask₁ T → mask₀ T) (y : m ≤ n) :
    Shade J g via ρ₀ seat s₀ l₀ i s₁ l₁ j mask₁ n := by
  intro G;obtain ⟨U,k,t,h⟩ := v G
  exact ⟨U,k,t,h.weaken x y⟩
theorem Shade.more (v : Shade J g via ρ₀ seat s₀ l₀ i s₁ l₁ j mask₀ m) (y : m ≤ n) :
    Shade J g via ρ₀ seat s₀ l₀ i s₁ l₁ j mask₀ n :=
  v.weaken (fun _ => id) y

theorem Shade.chain (v : Shade J g via ρ₀ seat s₀ l₀ i s₁ l₁ j mask₀ m)
    (w : Shade J g via ρ₀ seat s₁ l₁ j s₂ l₂ k mask₀ n)
    (h : Curtain J g chan via seat) :
    Shade J g via ρ₀ seat s₀ l₀ i s₂ l₂ k mask₀ (m+n) := by
  intro G;obtain ⟨U,i,t,h₁⟩ := v G;obtain ⟨D,j,y,h₂⟩ := w U
  exact ⟨D,i+j,Runs.chain t y h.cache.laws,h₁.plus h₂⟩

theorem Shade.tick (h : Curtain J g chan via seat)
    (v : ∀ G, Process sens ρ₀ via s₀ l₀ (pairAt G (seat i)) s₁ l₁ (pairAt G (seat j)) 1) :
    Shade J g via ρ₀ seat s₀ l₀ i s₁ l₁ j mask₀ g.amt :=
  fun G => ⟨G,1,v G,Subset.refl _,fun _ _ => by rw [h.mat.scale,one_mul,add_comm]⟩

namespace Curtain
variable (cl : Curtain J g chan via seat)
include cl

theorem jump (h : op m₀ ≠ 8) (z : real m₀ = true) :
    Shade J g via ρ₀ seat s₀ (Front.post m₀ :: l₀) (k+1) s₀ l₀
      (advanceSkip (k+1) m₀) mask₀ g.amt :=
  .tick cl fun G => Front.post_send z (cl.cache.mask cl.mask G h z)

theorem endCall :
    Shade J g via ρ₀ seat s₀ (Front.post (endCall F) :: l₀) (k+1) s₀ l₀ k mask₀ g.amt :=
  cl.jump (m₀:=Front.endCall F) (k:=k) (by change 11 ≠ 8;decide) rfl

theorem next :
    Shade J g via ρ₀ seat s₀ (Front.post (nextCall F) :: l₀) (k+1) s₀ l₀ (k+1) mask₀ g.amt :=
  cl.jump (m₀:=nextCall F) (by change 10 ≠ 8;decide) rfl

theorem refund :
    Shade J g via ρ₀ seat s₀ (refund F :: l₀) (k+1) s₀ l₀ (k+1) mask₀ g.amt :=
  cl.jump (m₀:=WP.pop F) (by change 3 ≠ 8;decide) rfl

theorem give :
    Shade J g via ρ₀ seat s₀ (give s₀ i :: l₀) (k+1) s₀ l₀ (k+1) mask₀ g.amt :=
  cl.jump (m₀:=WP.push (Front.remember s₀ i)) (by change 2 ≠ 8;decide) rfl
end Curtain

end Pass
end NR15.WP
