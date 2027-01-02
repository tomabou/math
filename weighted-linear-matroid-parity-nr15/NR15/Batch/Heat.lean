import NR15.Batch.Channel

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


theorem chain
    (u : markStep loader (marked J fuel clk G₀) (some m₀) m₁ (marked J fuel clk G₁) i)
    (e : real m₁ = true)
    (v : pageStep F (filled J clk G₀) (some m₁) m₂ (filled J clk G₁) 0)
    (f : real m₂ = true)
    (t : chan z₀ [m₂] z₁ j) :
    channel J fuel loader clk chan (pairAt G₀ z₀) [m₀] (pairAt G₁ z₁) (i+j) := by
  have h := Port.pass v f t
  rw [zero_add] at h
  exact Port.pass u e h

theorem pass
    (v : select (params J clk) m₀ ≠ true ∨ addr m₀ ∈ G₀)
    (x : op m₀ ≠ 8) (g : relayAt (params J clk) (warmTable J G₀) m₀ = m₁)
    (e : real m₀ = true) (f : real m₁ = true) (t : chan z₀ [m₁] z₁ j)
    (fuel : P₀) (loader : Bool → ℕ → Vector F) :
    channel J fuel loader clk chan (pairAt G₀ z₀) [m₀] (pairAt G₀ z₁) j := by
  have r := chain (plain v x fuel loader) e (simple x g) f t
  rwa [zero_add] at r

theorem cache (w : Correct J loader) (v : chan.Laws) (fuel : P₀) :
    Cache J chan (channel J fuel loader warm chan) := by
  refine ⟨channel_laws v,?_,?_⟩
  · intro m z t k S x y r
    have a : select (params J warm) m ≠ true := by simp [select,params,warm,x]
    have b : relayAt (params J warm) (warmTable J S) m = storeAt J S m := by
      simp [relayAt,params,warm,x,storeAt]
    have c : real (storeAt J S m) = true := by
      rw [storeAt];split <;> exact y
    exact pass (.inl a) x b y c r fuel loader
  intro i x z S a b y e
  subst i
  rw [openOne]
  split
  next h =>
    have t : freshAt (params J warm) (bits S) (Front.announce x) ≠ true := by
      have r : addr (Front.announce x) ∈ S := h
      simp [freshAt,bits,r]
    have g : markStep loader (marked J fuel warm S) (some (Front.announce x)) (WP.blank F)
        (marked J fuel warm S) 0 := by
      refine ⟨rfl,WP.blank F,?_,rfl⟩
      simp only [marked,mark,Option.getD_some,ite_eq_right t];rfl
    rw [insert_eq_of_mem h]
    exact v.layer.head g rfl
  next h =>
    have q := enriched (m₀:=Front.announce x) (clk:=warm) (G₀:=S) rfl h w b a e fuel
    have g := pass_enriched (m₀:=Front.announce x) (clk:=warm) (J:=J) (G₀:=S)
      (m₁:=WP.blank F) rfl
    exact Port.pass (i:=0) q rfl (v.head g rfl)

theorem channel_relay (c : Relay chan M.conf z) (S : Finset ℕ) :
    Relay (channel J fuel loader clk chan) M.conf (S,z) := by
  refine ⟨channel_laws c.laws,?_⟩
  intro r m x y
  have u : op m < 7 := of_decide_eq_true (Bool.and_eq_true_iff.mp y).2
  have a : op m ≠ 8 := by omega
  have b : op m ≠ 9 := by omega
  have d : op m ≠ 12 := by omega
  have e : select (params J clk) m ≠ true := by simp [select,a,d]
  have v : relayAt (params J clk) (warmTable J S) m = m := by simp [relayAt,a,b,d]
  exact pass (.inl e) a v x x (c.send r m x y) fuel loader

end Batch
end NR15.WP
