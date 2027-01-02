import NR15.Line.Bonus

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

def spot (J : Zone D₀ X) (T : Caps) (i : ℕ) :=
  if M.charged T i then J.fee i else 0

def reserveFee (J : Zone D₀ X) (T : Caps) (i : ℕ) :=
  spot J T i + 64*M.scale

def asleep (M : Model R V A) (idx : Index F) :=
  (range M.tickets).filter fun i => active idx i = false

def savings (J : Zone D₀ X) (T : Caps) (idx : Index F) :=
  ∑ i ∈ asleep M idx, reserveFee J T i

theorem savings_le (J : Zone D₀ X) (T : Caps) (idx : Index F) :
    savings J T idx ≤ ∑ i ∈ range M.tickets, reserveFee J T i :=
  sum_le_sum_of_subset (filter_subset ..)

theorem savings_mono (v : Retain idx idx₁) :
    savings J T idx₁ ≤ savings J T idx :=
  sum_le_sum_of_subset fun _ y => mem_filter.mpr
    ⟨(mem_filter.mp y).1,v.before (mem_filter.mp y).2⟩

theorem savings_one (v : active idx i = false) (x : i < M.tickets) :
    savings J T (record idx i f₀) + reserveFee J T i ≤ savings J T idx := by
  have h : i ∈ asleep M idx := mem_filter.mpr ⟨mem_range.mpr x,v⟩
  unfold savings
  rw [←sum_erase_add _ _ h]
  refine Nat.add_le_add_right (sum_le_sum_of_subset ?_) _
  intro j y
  obtain ⟨r,t⟩ := mem_filter.mp y
  have w : j ≠ i := by
    rintro rfl;simp [record,active,store_same] at t
  exact mem_erase.mpr ⟨w,mem_filter.mpr ⟨r,(Retain.record v f₀).before t⟩⟩

theorem savings_use (v : active idx i = false) (x : i < M.tickets) :
    reserveFee J T i ≤ savings J T idx :=
  single_le_sum (f:=reserveFee J T) (fun _ _ => Nat.zero_le _)
    (show i ∈ asleep M idx from mem_filter.mpr ⟨mem_range.mpr x,v⟩)

def purse (J : Zone D₀ X) (g : Front.Book R V A sens)
    (box : Station D₀ Z Y) (o : Atlas R V A) (T : Caps) (w : Point M Y) :=
  box.budget w.map o T w.base + remainder J T (box.log w.base) +
    64*quota J.cfg g w.row*M.scale + savings J T w.row

theorem purse_init (e : At J g box root L w₀) (h : Handling J chan box)
    (u : Init J w₀.map q i) :
    purse J g box o T (w₀.reset q) ≤ purse J g box o T w₀ := by
  have t := h.cheaper e.ok u.low o T
  dsimp only [purse,Point.reset]
  omega

theorem purse_change (w : Point M Y) (r : Reply F) :
    purse J g box o T (w.change r) = purse J g box o T w := rfl

theorem used_fee (e : Receipt J g box root L f₀ f₁ a b w₀ w₁ k) :
    64*quota J.cfg g w₁.row*M.scale + 64*M.scale ≤
      64*quota J.cfg g w₀.row*M.scale := by
  rw [←Nat.add_mul,←Nat.mul_succ]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 e.falls)

theorem same_savings (e : Receipt J g box root L f₀ f₁ a b w₀ w₁ k) :
    savings J T w₁.row = savings J T w₀.row := by
  simp only [savings,asleep,active,e.same];rfl

end Line
end NR15.WP
