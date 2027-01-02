import NR15.Batch.Heat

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

open Back (Film Shape Index Job idOf key lazy fillHead)
open Line
namespace Batch
variable {M : Model R V A} {D₀ D₁ D₂ : Level M} {o₁ o₂ : Atlas R V A}
  {s₀ s₁ : Front.State F X} {f₀ f₁ f₂ : Film F}

variable {a₀ a₁ a₂ : Log F}
variable {box : Station D₀ Z Y} {u₀ u₁ u₂ : Y}
variable {J : Zone D₀ X} {g : Front.Book R V A sens} {idx idx₁ idx₂ : Index F}
variable {w₀ w₁ w₂ w₃ w₄ : Point M Y} {deck : Deck F} {l₀ l₁ l₂ : List (Job F)}
  {tariff : Rate (Back.State F X)}
variable {P₀ : Type} {fuel : P₀} {rate₀ δ : ℝ}
  {m₀ m₁ m₂ : Msg F} {G₀ G₁ G₂ : Finset ℕ}
  {z₀ z₁ z₂ : Z × Hub F}
open Pass (Cache CacheChan warmTable pairAt loadCost storeAt openOne reserveHot)

variable {clk : Mode} {cfg : Params} {loader : Bool → ℕ → Vector F}
  {tags tags' : Marks P₀} {pg pg' : Page F}


structure Query (m : Msg F) (x : Film F) (y : Head F) (b : Bool) : Prop where
  tag : op m = 12
  first : (heads m).1 = x.1
  second : (heads m).2 = y
  lazy : firstFlag m = Back.lazy x
  other : secondFlag m = b

def rewriteWith (x : Head F) (y : Head F) (b : Bool) : Msg F :=
  (((12,0,0),(b,0,Atlas.direct F 0)),(y,x),(WP.blank F).2.2)

theorem inp (x y : Film F) : Query (Back.query x y) x y.1 (lazy y) :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem swapped (x : Head F) (y : Film F) :
    Query (rewriteWith x y.1 (lazy y)) y x true := ⟨rfl,rfl,rfl,rfl,rfl⟩

def out (J : Zone D₀ X) (clk : Mode) (x : Film F) (y : Head F) (b : Bool) :=
  if clk.2 then probe (y,J.head x) else
  if existsAt (params J clk) (J.head x) then rewriteWith (J.head x) y b
  else weld F (name (J.head x)) (name y)

def want (J : Zone D₀ X) (x : Film F) := lazy x = true ∧ D₀.cut ≤ idOf x
instance (J : Zone D₀ X) (x : Film F) : Decidable (want J x) := by
  unfold want;infer_instance

theorem actual (v : Export J f₀ a) :
    existsAt (params J clk) (J.head f₀) = true ↔ Present R a := by
  have t : ticket (J.head f₀) = idOf f₀ := rfl
  change (decide (ticket (J.head f₀) < D₀.cut) ||
    (decide (0 < lo (J.fill f₀)) && decide (lo (J.fill f₀) ≤ D₀.cut))) = true ↔ _
  rw [t,Bool.or_eq_true,Bool.and_eq_true]
  simp only [decide_eq_true_eq]
  rcases lt_or_ge (idOf f₀) D₀.cut with l|l
  · exact iff_of_true (.inl l) (by rw [←(v.before l).2];exact M.dag.live _ (v.before l).1)
  rw [(v.shown l).live v.pure.1];simp [l.not_gt]

theorem out_real (J : Zone D₀ X) (clk : Mode) (x : Film F) (y : Head F) (b : Bool) :
    real (out J clk x y b) = true := by rw [out];split_ifs <;> rfl

theorem head_at (v : Export J f₀ a) : fillHead f₀.1 (J.fill f₀) = J.head f₀ :=
  D₀.token_eq _ v.named rfl v.color

theorem window (v : Export J f₀ a) (w : want J f₀) :
    idOf f₀ ∈ V ∧ J.on (idOf f₀) :=
  ⟨(v.direct w.1).2.1,w.2,(v.direct w.1).1⟩

namespace Query
variable (yQ : Query m₀ f₀ x₁ β)
include yQ
theorem number : addr m₀ = idOf f₀ := by rw [addr,yQ.first];rfl
theorem color : inkAt m₀ = Back.ink f₀ := by rw [inkAt,yQ.first];rfl

theorem chosen (w : clk.1 = false) :
    select (params J clk) m₀ = true ↔ want J f₀ := by
  simp [select,params,w,low,yQ.tag,yQ.lazy,yQ.number,want]

theorem hit (z : clk.1 = false) (v : Export J f₀ a)
    (h : want J f₀ → idOf f₀ ∈ G₀) :
    relayAt (params J clk) (warmTable J G₀) m₀ = out J clk f₀ x₁ β := by
  have d : read (params J clk) (warmTable J G₀) m₀ = J.head f₀ := by
    rw [← head_at v,read]
    simp only [Zone.fill,yQ.number,yQ.first,yQ.lazy,low,params]
    split
    · rfl
    next x =>
      split
      next t => rw [warmTable,ite_eq_left (h ⟨t,not_lt.mp x⟩)]
      rfl
  have x : (params J clk).1.1 = false := z
  rw [relayAt,x,ite_eq_right Bool.false_ne_true,ite_eq_left (by rw [yQ.tag];rfl),
      pushRight,d,out]
  simp only [swap,rewriteWith,params,yQ.second,yQ.other] <;> rfl

theorem miss (z : clk.1 = false) (v : Export J f₀ a) (w : want J f₀) (G : Finset ℕ) :
    relayAt (params J clk) (warmTable J (insert (addr m₀) G))
      (attach (named m₀) (J.read (addr m₀))) = out J clk f₀ x₁ β := by
  let m := attach (named m₀) (J.read (addr m₀))
  have d : read (params J clk) (warmTable J (insert (addr m₀) G)) m = J.head f₀ := by
    rw [←head_at v,read]
    simp only [show addr m = addr m₀ from rfl, show firstFlag m = firstFlag m₀ from rfl,
      show (heads m).1 = fillHead (heads m₀).1 (J.read (addr m₀)) from rfl,
      Zone.fill,yQ.number,yQ.first,yQ.lazy,low,params,w.1,ite_eq_right w.2.not_gt,
      ite_true,warmTable,mem_insert_self]
    rfl
  have x : (params J clk).1.1 = false := z
  change relayAt _ _ m = _
  rw [relayAt,x,ite_eq_right Bool.false_ne_true,ite_eq_left (by rfl),pushRight,d,out]
  simp only [swap,rewriteWith,params,show (heads m).2 = x₁ from yQ.second,
    show secondFlag m = β from yQ.other] <;> rfl
end Query

end Batch
end NR15.WP
