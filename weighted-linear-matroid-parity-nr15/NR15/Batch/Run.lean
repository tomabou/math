import NR15.Batch.Format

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


def added (J : Zone D₀ X) (G : Finset ℕ) (x : Film F) :=
  if want J x then insert (idOf x) G else G

def time (J : Zone D₀ X) (G : Finset ℕ) (x : Film F) :=
  if want J x then openOne J G (idOf x) else 0

theorem earns (v : Export J f₀ a) (s : given J o T f₀) (G : Finset ℕ) :
    time J G f₀ * M.scale + reserveHot J T (added J G f₀) ≤ reserveHot J T G := by
  unfold time added
  split
  next w => exact Pass.reserve_one (window v w).2 v.small (s.paid w.2)
  simp

theorem transit (h : Query m₀ f₀ x₁ β) (z : clk.1 = false) (v : Export J f₀ a)
    (c : Correct J loader) (t : chan z₀ [out J clk f₀ x₁ β] z₁ k)
    (G : Finset ℕ) (fuel : P₀) :
    channel J fuel loader clk chan (pairAt G z₀) [m₀] (pairAt (added J G f₀) z₁)
      (time J G f₀ + k) := by
  have u : op m₀ ≠ 8 := by rw [h.tag];decide
  have r : real m₀ = true := by rw [real,h.tag];rfl
  have e := out_real J clk f₀ x₁ β
  by_cases y : want J f₀
  · rw [time,added,ite_eq_left y,ite_eq_left y,openOne]
    split
    next b =>
      rw [insert_eq_of_mem b,zero_add]
      exact pass (.inr (h.number.symm ▸ b)) u (h.hit z v (fun _ => b)) r e t fuel loader
    next b =>
      obtain ⟨a₁,a₂⟩ := window v y
      have m := enriched (G₀:=G) ((h.chosen z).mpr y)
        (by rwa [h.number]) c (by rwa [h.number]) (by rwa [h.number])
        (by rw [h.number,h.color,v.color]) fuel
      have p := chain m rfl (pass_enriched (h.miss z v y G)) e t
      rwa [h.number] at p
  rw [time,added,ite_eq_right y,ite_eq_right y,zero_add]
  exact pass (.inl (mt (h.chosen (J:=J) z).mp y)) u (h.hit z v (fun t => (y t).elim))
    r e t fuel loader

def stack (J : Zone D₀ X) (fuel : P₀) (f : Bool → ℕ → Vector F) (chan : Channel F Z) :=
  channel J fuel f left (channel J fuel f right chan)

def joinAt (G H : Finset ℕ) (z : Z × Hub F) := pairAt G (pairAt H z)

theorem pass_both (c : Correct J loader) (x : Export J f₀ a) (y : Export J f₁ b)
    (e : Present R a) (t : chan z₀ [probe (J.head f₀,J.head f₁)] z₁ k)
    (G H : Finset ℕ) (fuel : P₀) :
    stack J fuel loader chan (joinAt G H z₀) [Back.query f₀ f₁]
      (joinAt (added J G f₀) (added J H f₁) z₁) (time J G f₀ + (time J H f₁ + k)) := by
  have h := transit (clk:=right) (swapped (J.head f₀) f₁) rfl y c t H fuel
  apply transit (inp f₀ f₁) rfl x c
  have u : out J left f₀ f₁.1 (lazy f₁) = rewriteWith (J.head f₀) f₁.1 (lazy f₁) := by
    rw [out,ite_eq_right (show left.2 ≠ true from Bool.false_ne_true),ite_eq_left ((actual (clk:=left) x).mpr e)]
  rw [u];exact h

theorem pass_empty (c : Correct J loader) (x : Export J f₀ a) (y : Export J f₁ b)
    (e : ¬Present R a) (t : chan z₀ [weld F (key f₀) (key f₁)] z₁ 0)
    (G H : Finset ℕ) (fuel : P₀) :
    stack J fuel loader chan (joinAt G H z₀) [Back.query f₀ f₁]
      (joinAt (added J G f₀) H z₁) (time J G f₀) := by
  let w := weld F (key f₀) (key f₁)
  have h : channel J fuel loader right chan (pairAt H z₀) [w] (pairAt H z₁) 0 :=
    pass (m₀:=w) (m₁:=w) (G₀:=H) (clk:=right) (J:=J) (.inl Bool.false_ne_true) (by change (1:ℕ) ≠ 8;decide) rfl rfl rfl t fuel loader
  have u : out J left f₀ f₁.1 (lazy f₁) = w := by
    rw [out,ite_eq_right (show left.2 ≠ true from Bool.false_ne_true),ite_eq_right (mt (actual (clk:=left) x).mp e)]
    change weld F (D₀.key (idOf f₀)) _ = _
    rw [←x.named];rfl
  rw [←u] at h
  exact transit (clk:=left) (inp f₀ f₁) rfl x c h G fuel

end Batch
end NR15.WP
