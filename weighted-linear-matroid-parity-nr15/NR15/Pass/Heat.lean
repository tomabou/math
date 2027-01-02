import NR15.Line.Loop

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

/-- The intermediate layer fills requested real columns, in batches.
The charge is for the first occurrence of each address. -/
def loadCost (J : Zone D₀ X) (i : ℕ) :=
  ((side J.cfg.total (M.ink i)).1 / M.scale + 1)

def reserveHot (J : Zone D₀ X) (T : Caps) (G : Finset ℕ) :=
  ∑ i ∈ admissible J T \ G, loadCost J i * M.scale

def warmTable (J : Zone D₀ X) (G : Finset ℕ) : Shape F :=
  fun i => if i ∈ G then J.read i else empty F

def openOne (J : Zone D₀ X) (G : Finset ℕ) (i : ℕ) :=
  if i ∈ G then 0 else loadCost J i

def storeAt (J : Zone D₀ X) (G : Finset ℕ) (m : Msg F) :=
  if op m = 9 then Back.augment m (warmTable J G) else m

abbrev CacheChan (F Z : Type) := Channel F (Finset ℕ × Z)
variable {via : CacheChan F Z} {z₀ z₁ : Z × Hub F}

def pairAt (G : Finset ℕ) (v : Z × Hub F) : (Finset ℕ × Z) × Hub F := ((G,v.1),v.2)
structure Cache (J : Zone D₀ X) (chan : Channel F Z) (via : CacheChan F Z) : Prop where
  laws : via.Laws
  move : ∀ {m z t k S}, op m ≠ 8 → real m = true → chan z [storeAt J S m] t k →
    via (pairAt S z) [m] (pairAt S t) k
  fill : ∀ {i : ℕ} {x : Head F} {z} {S : Finset ℕ}, J.on i → i ∈ V →
    ticket x = i → kind x = M.ink i →
    via (pairAt S z) [Front.announce x] (pairAt (insert i S) z) (openOne J S i)

theorem reserve_pass (a : G₀ ⊆ G₁) :
    reserveHot J T G₁ ≤ reserveHot J T G₀ :=
  sum_le_sum_of_subset (sdiff_subset_sdiff (Subset.refl _) a)

theorem reserve_one (x : J.on i) (h : i < M.tickets) (v : M.charged T i) :
    openOne J G₀ i * M.scale + reserveHot J T (insert i G₀) ≤ reserveHot J T G₀ := by
  rw [openOne]
  split
  · rw [zero_mul,zero_add];exact reserve_pass (subset_insert ..)
  next u =>
    have y : i ∈ admissible J T \ G₀ :=
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_range.mpr h,x,v⟩,u⟩
    unfold reserveHot
    rw [←sum_erase_add _ _ y,add_comm]
    refine Nat.add_le_add_right (sum_le_sum_of_subset ?_) _
    simp only [subset_iff,mem_erase,mem_sdiff,mem_insert]
    grind

theorem Cache.relay (v : Cache J chan via) (h : Relay chan M.conf z) (S : Finset ℕ) :
    Relay via M.conf (S,z) := by
  refine ⟨v.laws,?_⟩
  intro r m x y
  have u : op m < 7 := of_decide_eq_true (Bool.and_eq_true_iff.mp y).2
  apply v.move (z:=(z,false,r)) (t:=(z,Apply M.conf r m)) (by omega) x
  rw [storeAt,ite_eq_right (by omega)];exact h.send _ _ x y

end Pass
end NR15.WP
