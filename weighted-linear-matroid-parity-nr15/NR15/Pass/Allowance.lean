import NR15.Pass.Suspend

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


def privateFee (J : Zone D₀ X) (i : ℕ) :=
  if J.on i then D₀.fee i else 0

def spare (J : Zone D₀ X) (s : Index F) (i : ℕ) :=
  if J.top.cut ≤ i ∧ active s i = false then D₀.fee i else 0

def combo (J : Zone D₀ X) (s : Index F) (i j : ℕ) :=
  if J.top.cut ≤ i ∧ J.top.cut ≤ j ∧ active s i = false ∧ active s j = false ∧
    M.ink i = M.ink j then D₀.fee i else 0

def tickets (J : Zone D₀ X) (s : Index F) (i j : ℕ) :=
  2*spare J s i + 2*spare J s j + combo J s i j

def payback (J : Zone D₀ X) (s : Index F) (j : ℕ) := 3*spare J s j

def outstanding (J : Zone D₀ X) (T : Caps) (s : Index F) :=
  ∑ i ∈ (asleep M s).filter (M.charged T), privateFee J i

def escrow (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (o : Atlas R V A) (T : Caps) (w : Point M Y) :=
  purse J g box o T w + outstanding J T w.row

def balance (J : Zone D₀ X) (g : Book R V A sens) (box : Station D₀ Z Y)
    (o : Atlas R V A) (T : Caps) (w : Point M Y) (G : Finset ℕ) :=
  escrow J g box o T w + reserveHot J T G

def score (J : Zone D₀ X) (i : ℕ) := 256*J.fee i + 4*privateFee J i

def carry (J : Zone D₀ X) (i k : ℕ) := 48*J.fee i + 4*k + privateFee J i

def localCost (J : Zone D₀ X) (idx : Index F) (i j k : ℕ) :=
  carry J i k + tickets J idx i j

theorem outstanding_mono (v : Retain idx idx₁) :
    outstanding J T idx₁ ≤ outstanding J T idx :=
  sum_le_sum_of_subset fun _ y => mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp y).1).1,
      v.before (mem_filter.mp (mem_filter.mp y).1).2⟩,(mem_filter.mp y).2⟩

theorem outstanding_one (v : Retain idx idx₁) (x : i < M.tickets)
    (h : active idx i = false) (t : active idx₁ i = true) (l : M.charged T i) :
    outstanding J T idx₁ + privateFee J i ≤ outstanding J T idx := by
  have w : i ∈ (asleep M idx).filter (M.charged T) :=
    mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr x,h⟩,l⟩
  rw [outstanding,outstanding,←sum_erase_add _ _ w]
  refine Nat.add_le_add_right (sum_le_sum_of_subset ?_) _
  intro j y
  obtain ⟨s,e⟩ := mem_filter.mp y
  obtain ⟨a,b⟩ := mem_filter.mp s
  exact mem_erase.mpr ⟨fun h => Bool.false_ne_true (b.symm.trans (h.symm ▸ t)),
    mem_filter.mpr ⟨mem_filter.mpr ⟨a,v.before b⟩,e⟩⟩

theorem spare_bound (J : Zone D₀ X) (idx : Index F) (i) : spare J idx i ≤ D₀.fee i := by
  unfold spare;split <;> omega

theorem no_spare (v : i < J.top.cut ∨ active idx i = true) : spare J idx i = 0 := by
  unfold spare;split_ifs <;> grind

theorem no_payback (v : i < J.top.cut ∨ active idx i = true) : payback J idx i = 0 := by
  rw [payback,no_spare v,mul_zero]

theorem lift_spare (h : active idx i = false) : liftFee J a₀ i ≤ 2*spare J idx i := by
  unfold spare
  by_cases v : J.top.cut ≤ i
  · rw [ite_eq_left ⟨v,h⟩];exact lift_le ..
  rw [lift_old (.inl (not_le.mp v))];omega

theorem extra_tickets (h : active idx i = false) (t : active idx j = false) :
    extra J a₀ i j ≤ tickets J idx i j := by
  by_cases x : J.top.cut ≤ i
  · by_cases y : J.top.cut ≤ j
    · simpa [tickets,combo,spare,h,t,x,y] using (extra_le (a₀:=a₀) x y)
    rw [extra_symm,extra_old (.inl (not_le.mp y)),tickets]
    exact (lift_spare h).trans (by omega)
  rw [extra_old (.inl (not_le.mp x)),tickets]
  exact (lift_spare t).trans (by omega)

theorem scale_fee (J : Zone D₀ X) (i : ℕ) : M.scale ≤ J.fee i :=
  Nat.le_add_left ..

theorem small_fee (m : Match J g) (i : ℕ) : g.weight i + 1 + M.scale = J.fee i := by
  rw [←m.coin,Front.coin,m.scale];omega

end Pass
end NR15.WP
