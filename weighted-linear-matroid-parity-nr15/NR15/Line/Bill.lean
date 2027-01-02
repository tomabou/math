import NR15.Line.Purse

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

theorem Receipt.left (e : Receipt J g box root L f₀ f₁ a b w₀ w₁ k)
    (s : Signal J w₀.map (box.log w₀.base) f₀ f₁ a b) (u : idOf f₀ ≠ idOf f₁)
    (z : condition J o T f₀ f₁ a) :
    remainder J T (box.log w₁.base) + delivery J (box.log w₀.base) f₀ f₁ a ≤
      remainder J T (box.log w₀.base) + extra J (box.log w₀.base) (idOf f₀) (idOf f₁) := by
  classical
  rw [e.issued,updated,delivery]
  split
  next h => exact rem_send s.source s.right.toExport u z.1 (z.2.1 h)
  exact Nat.le_add_right ..

theorem Receipt.fee (e : Receipt J g box root L f₀ f₁ a b w₀ w₁ k)
    (s : Signal J w₀.map (box.log w₀.base) f₀ f₁ a b) (u : idOf f₀ ≠ idOf f₁)
    (w : w₁.map.Next o) (r : M.bank o T) (v : box.Safe o T w₀.base) (z : condition J o T f₀ f₁ a) :
    box.Safe o T w₁.base ∧
    (1+k)*M.scale + purse J g box o T w₁ + 31*M.scale ≤
      purse J g box o T w₀ + extra J (box.log w₀.base) (idOf f₀) (idOf f₁) := by
  obtain ⟨h,t⟩ := e.paid o T w r v z
  have l := e.left s u z
  have m := used_fee e
  refine ⟨h,?_⟩
  rw [add_mul,one_mul,purse,purse,same_savings e];omega

theorem fee_won (e : At J g box root L w₀)
    (s : Signal J w₀.map (box.log w₀.base) f₀ f₁ a b)
    (x : idOf f₀ ∈ g.domain) (d : idOf f₁ ∈ g.domain)
    (y : ¬same J.cfg.tall w₀.row f₀ f₁)
    (p₀ : box.Won w₀.map q w₀.base (J.head f₀) (J.head f₁) a b k)
    (w : q.Next o) (r : M.bank o T) (v : box.Safe o T w₀.base)
    (z : given J o T f₀) (t : given J o T f₁) (h : M.prize T D₀.cut a b) :
    (1+k)*M.scale + 31*M.scale + savings J T w₀.row ≤
      purse J g box o T w₀ + extra J (box.log w₀.base) (idOf f₀) (idOf f₁) := by
  have u : idOf f₀ ≠ idOf f₁ := fun m => y (congrArg (Heap.label J.cfg.tall w₀.row.1) m)
  have l := p₀ o T w r v ⟨z,t⟩ h
  have t := rem_send (a₀:=box.log w₀.base) s.source s.right.toExport u z t
  have a₁ : 64*M.scale ≤ 64*quota J.cfg g w₀.row*M.scale :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.zero_lt_of_lt (e.dir.sent.falls x d y)))
  change k*M.scale ≤ _ + (fare D₀ (box.log w₀.base) (idOf f₀) (idOf f₁) + 32*M.scale) at l
  rw [add_mul,one_mul,purse];omega

def margin (_d : Level M) (idx : Index F) (f x : Film F) :=
  if Heap.label M.conf.1.1 idx.1 (idOf f) = Heap.label M.conf.1.1 idx.1 (idOf x) then 0 else 30*M.scale

end Line
end NR15.WP
