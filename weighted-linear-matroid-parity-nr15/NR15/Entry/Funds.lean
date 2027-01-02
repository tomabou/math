import NR15.Entry.Create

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

variable {lim₀ lim₁ : ℕ} {st₀ : Back.Context F}
open Front (Direct Turn Protect remember)

open Issued (turned forward)

variable {g₀ g₁ g₂ : Book R V A sens}
open Front (fresh assign limit work save cell measured register keyAt)
open Log (Fresh)


def spareCost (J : Zone D₀ X) (i : ℕ) := score J i + J.fee i

def unused (J : Zone D₀ X) (g : Book R V A sens) (T : Caps) :=
  ∑ i ∈ entitled M T M.tickets \ g.domain, spareCost J i

def vault (J : Zone D₀ X) (g : Book R V A sens) (s : Front.State F X) (idx : Index F) :=
  ∑ i ∈ standing g s, payback J idx i

def deposit (J : Zone D₀ X) (l : Log F) (idx : Index F) (i : ℕ) :=
  if Fresh J.top l i then payback J idx i else 0

def countReg (s : Front.State F X) (x : Head F) :=
  Front.work s x / Front.rate s + 1

def drawer (J : Zone D₀ X) (g : Book R V A sens) (T : Caps) (s : Front.State F X)
    (idx : Index F) :=
  holdings J g T s M.tickets + unused J g T + vault J g s idx

theorem Board.no_rep (e : Board J g s₀ a₀) (u : i ∉ g.domain) :
    i ∉ standing g s₀ := fun t => u ((Chief.equiv e.fit).mpr t).mem

theorem Change.stand (v : Change J g g₁ p s₀ a₀ x₁ a) :
    standing g₁ (assign s₀ x₁) = insert (minId s₀ (ticket x₁)) (standing g s₀) := by
  rw [standing,standing,Board.unchanged,leaders,leaders,v.exact_dom,image_insert]

theorem Change.cost (v : Change J g g₁ p s₀ a₀ x₁ a) (e : Board J g s₀ a₀)
    (h : Letter J.top p x₁ a) (w : Fresh J.top a₀ (ticket x₁)) (idx : Index F)
    (z : Granted J.top o T x₁) :
    drawer J g₁ T (assign s₀ x₁) idx + J.fee (ticket x₁) =
      drawer J g T s₀ idx + deposit J a₀ idx (ticket x₁) := by
  have m := e.absent h w
  have t := e.no_rep m
  have l : ticket x₁ ∈ entitled M T M.tickets :=
    mem_filter.mpr ⟨mem_range.mpr h.small,z.paid w.1⟩
  have r := v.stand
  rw [e.newFixed h w] at r
  have c : receipts M g₁ T (assign s₀ x₁) M.tickets =
      insert (ticket x₁) (receipts M g T s₀ M.tickets) := by
    unfold receipts
    rw [r];ext i; simp only [mem_inter,mem_insert];grind
  have d : entitled M T M.tickets \ g.domain =
      insert (ticket x₁) (entitled M T M.tickets \ g₁.domain) := by
    rw [v.exact_dom];ext i;simp only [mem_sdiff,mem_insert];grind
  have a : ticket x₁ ∉ receipts M g T s₀ M.tickets := fun u => t (mem_inter.mp u).1
  have b : ticket x₁ ∉ entitled M T M.tickets \ g₁.domain :=
    fun u => (mem_sdiff.mp u).2 v.key
  unfold drawer holdings vault unused
  rw [c,r,d,sum_insert a,sum_insert b,sum_insert t,deposit,ite_eq_left w,spareCost]
  omega

theorem Change.pay (v : Change J g g₁ p s₀ a₀ x₁ a) (e : Board J g s₀ a₀)
    (h : Letter J.top p x₁ a) (idx : Index F) (z : Granted J.top o T x₁) :
    countReg s₀ x₁*M.scale + drawer J g₁ T (assign s₀ x₁) idx ≤
      drawer J g T s₀ idx + M.scale + deposit J a₀ idx (ticket x₁) := by
  rw [countReg,Front.work,e.fit.rate,e.mat.scale]
  split
  next w =>
    have t := (e.fresh_iff h.small rfl).mp w
    have r := v.cost e h t idx z
    have l : (Front.panel s₀ (kind x₁)).1 ≤ J.fee (ticket x₁) := by
      rw [Front.panel,h.kind,Front.slab,e.fit.mode,Zone.fee,Settings.tile,e.mat.shape.mode]
      omega
    have y := Nat.div_mul_le_self (Front.panel s₀ (kind x₁)).1 M.scale
    rw [Nat.succ_mul];omega
  next w =>
    have l := mt (e.fresh_iff h.small rfl).mpr w
    have x : ticket x₁ ∈ g.domain := by
      rcases lt_or_ge (ticket x₁) J.top.cut with t|t
      · exact g.tiles _ (h.before t).1 (show ticket x₁ < g.hi by rwa [e.mat.hi])
      exact ((e.log _).mp (by_contra fun y => l ⟨t,y⟩)).2
    simp only [drawer,holdings,receipts,unused,vault,standing,leaders,Board.unchanged,
      v.exact_dom,insert_eq_of_mem x,Nat.zero_div,zero_add,one_mul]
    omega

end Pass
end NR15.WP
