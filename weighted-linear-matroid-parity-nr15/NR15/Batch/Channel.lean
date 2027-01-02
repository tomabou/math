import NR15.Batch.Page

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


def markStep (loader : Bool → ℕ → Vector F) : Act (Marks P₀) (Msg F) :=
  fun s r m v i => true = r.isSome ∧
    ∃ y, mark s (r.getD (WP.blank F)) = ((v,i),y) ∧ render loader y = m

def pageStep (F : Type) [Field F] : Act (Page F) (Msg F) :=
  fun s r m v i => true = r.isSome ∧
    ∃ y, receive s (r.getD (WP.blank F)) = ((v,i),y) ∧ y = m

def bits (G : Finset ℕ) : Mem Bool := fun i => decide (i ∈ G)
def marked (J : Zone D₀ X) (fuel : P₀) (clk : Mode) (G : Finset ℕ) :
    Marks P₀ := (params J clk,fuel,bits G)
def filled (J : Zone D₀ X) (clk : Mode) (G : Finset ℕ) : Page F :=
  (params J clk,warmTable J G)

def install (J : Zone D₀ X) (fuel : P₀) (clk : Mode)
    (v : (Finset ℕ × Z) × Hub F) :=
  ((marked J fuel clk v.1.1,filled J clk v.1.1,v.1.2),v.2)

def channel (J : Zone D₀ X) (fuel : P₀) (loader : Bool → ℕ → Vector F)
    (clk : Mode) (chan : Channel F Z) : CacheChan F Z :=
  (stage (stage chan (pageStep F)) (markStep loader)).view (install J fuel clk)

def Correct (J : Zone D₀ X) (f : Bool → ℕ → Vector F) :=
  ∀ i ∈ V, J.on i → f (M.ink i) i = J.read i

theorem channel_laws (h : chan.Laws) :
    (channel J fuel loader clk chan).Laws :=
  (stage_laws (stage_laws h)).view _

theorem update_bits (G : Finset ℕ) (i : ℕ) : store (bits G) i true = bits (insert i G) := by
  ext k
  by_cases e : k = i
  · subst k;simp [bits]
  rw [store_other _ _ e];simp [bits,e]

theorem update_shape (J : Zone D₀ X) (G : Finset ℕ) (i : ℕ) :
    store (warmTable J G) i (J.read i) = warmTable J (insert i G) := by
  funext k
  by_cases e : k = i
  · subst k;simp [warmTable]
  rw [store_other _ _ e];simp [warmTable,e]

theorem plain (v : select (params J clk) m₀ ≠ true ∨ addr m₀ ∈ G₀)
    (x : op m₀ ≠ 8) (fuel : P₀) (loader : Bool → ℕ → Vector F) :
    markStep loader (marked J fuel clk G₀) (some m₀) m₀ (marked J fuel clk G₀) 0 := by
  have n : freshAt (params J clk) (bits G₀) m₀ ≠ true := by
    rcases v with z|z <;> simp [freshAt,bits,z]
  refine ⟨rfl,m₀,?_,by rw [render,ite_eq_right x]⟩
  simp only [Option.getD_some,marked,mark,ite_eq_right n,ite_eq_right x]

theorem simple (x : op m₀ ≠ 8) (g : relayAt (params J clk) (warmTable J G₀) m₀ = m₁) :
    pageStep F (filled J clk G₀) (some m₀) m₁ (filled J clk G₀) 0 := by
  refine ⟨rfl,m₁,?_,rfl⟩
  simp only [Option.getD_some,receive,fetch,ite_eq_right x,filled,g]

theorem enriched (v : select (params J clk) m₀ = true) (y : addr m₀ ∉ G₀)
    (w : Correct J loader) (a : addr m₀ ∈ V) (b : J.on (addr m₀))
    (e : inkAt m₀ = M.ink (addr m₀)) (fuel : P₀) :
    markStep loader (marked J fuel clk G₀) (some m₀)
      (attach (named m₀) (J.read (addr m₀))) (marked J fuel clk (insert (addr m₀) G₀))
      (loadCost J (addr m₀)) := by
  have t : freshAt (params J clk) (bits G₀) m₀ = true := by simp [freshAt,v,bits,y]
  refine ⟨rfl,named m₀,?_,?_⟩
  · simp only [Option.getD_some,marked,mark,ite_eq_left t]
    rw [update_bits,e];rfl
  change attach (named m₀) (loader (inkAt m₀) (addr m₀)) = _
  rw [e,w _ a b]

theorem pass_enriched (v : relayAt (params J clk) (warmTable J (insert (addr m₀) G₀))
    (attach (named m₀) (J.read (addr m₀))) = m₁) :
    pageStep F (filled J clk G₀) (some (attach (named m₀) (J.read (addr m₀))))
      m₁ (filled J clk (insert (addr m₀) G₀)) 0 := by
  refine ⟨rfl,m₁,?_,rfl⟩
  rw [Option.getD_some,receive]
  have u : fetch (filled J clk G₀) (attach (named m₀) (J.read (addr m₀))) =
      warmTable J (insert (addr m₀) G₀) := update_shape ..
  dsimp only [filled]
  rw [show fetch (params J clk, warmTable J G₀) _ = _ from u,v]

end Batch
end NR15.WP
