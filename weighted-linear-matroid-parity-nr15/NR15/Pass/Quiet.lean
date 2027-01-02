import NR15.Pass.Shade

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


def Muted (J : Zone D₀ X) (g : Book R V A sens) (via : CacheChan F Z)
    (ρ : Rate (Front.State F X)) (seat : ℕ → Z × Hub F)
    (s : Front.State F X) (i j : ℕ) (r : Ref F) (k : ℕ) (t : Front.State F X)
    (P : Caps → Prop) :=
  ∀ d l, Shade J g via ρ seat s (proc i j r k :: l) (d+1) t l (d+1) P (allowance g s i k t)

def Quiet (J : Zone D₀ X) (g : Book R V A sens) (via : CacheChan F Z)
    (ρ : Rate (Front.State F X)) (seat : ℕ → Z × Hub F)
    (s : Front.State F X) (i j : ℕ) (r : Ref F) (k : ℕ) (t : Front.State F X)
    (P : Caps → Prop) :=
  ∀ d l, ∃ u, Shade J g via ρ seat s (childJobs i j r (trial sens s i j r k) l)
    (d+1) t l d P u ∧ labor g k (trial sens s i j r k)+u ≤ allowance g s i k t

theorem Quiet.mute (e : Quiet J g via ρ₀ seat s₀ i j ref₀ k s₁ (Grant J g p i u))
    (h : Curtain J g chan via seat) (q : Front.Query g s₀ i j a ref₀ k)
    (y : p.key (g.tag j) = p.key u) :
    Muted J g via ρ₀ seat s₀ i j ref₀ k s₁ (Grant J g p i u) := by
  intro d l
  let r := trial sens s₀ i j ref₀ k
  obtain ⟨m,t,w⟩ := e (d+1) l
  have b : Shade J g via ρ₀ seat s₀ (proc i j ref₀ k :: l) (d+1)
      s₀ (Front.post (Front.branch s₀ i j r) :: childJobs i j ref₀ r l) (d+1)
      (Grant J g p i u) ((Front.due k r / g.amt + 1)*g.amt) := by
    intro G
    obtain ⟨U,n,z,c,_⟩ := h.cache.notice h.mat q.step (seat (d+1)) G
      (mask₀:=Grant J g p i u) (fun _ v a t => Proofs.warm h.mat q.step y t a v)
    refine ⟨U,_,Front.branch_step h.cache.laws rfl q.step.limit z,?_⟩
    rw [q.fit.rate]
    have v := c.localFee (Front.due k r/g.amt+1)
    rw [add_zero,←h.mat.scale] at v
    exact v
  have z := h.jump (s₀:=s₀) (ρ₀:=ρ₀) (m₀:=Front.branch s₀ i j r)
    (mask₀:=Grant J g p i u) (k:=d) (l₀:=childJobs i j ref₀ r l) (by change 9 ≠ 8;decide) rfl
  exact ((b.chain z h).chain t h).more w

theorem Muted.borrow (e : Muted J g via ρ₀ seat s₀ i (minId s₀ j) ref₀ k s₁ mask₀)
    (h : Curtain J g chan via seat) (d : ℕ) (l : List (Front.Job F)) :
    Shade J g via ρ₀ seat s₀ (repeatJob i j ref₀ k :: l) (d+1) s₁ l (d+1) mask₀
      (g.amt + allowance g s₀ i k s₁ + g.amt) := by
  have v : Shade J g via ρ₀ seat s₀ (repeatJob i j ref₀ k :: l) (d+1) s₀
      (proc i (minId s₀ j) ref₀ k :: refund F :: l) (d+1) mask₀ g.amt :=
    .tick h fun G => Front.pivot_step (h.cache.mask h.mask G
      (m₀:=WP.push (Front.remember s₀ j)) (k:=d) (by change 2 ≠ 8;decide) rfl)
  exact (v.chain (e d _) h).chain h.refund h

end Pass
end NR15.WP
