import Rank2.Internal.Sheet
import Rank2.Internal.Price

/-! Dynamic chart reads. A once-built table gives the concrete row or
column address of a variable and one of its two local coordinates. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal

abbrev RowAddr (A : Wire) (m : ℕ) := Code A (Addr (Ax m))
abbrev SiteAddr (A : Wire) (m : ℕ) := Code A (Addr (Fin m))
abbrev Fetch (A : Wire) (m : ℕ) := RowAddr A m → RowAddr A m → Code A Scalar
abbrev Layout (m : ℕ) := Table (Fin m) (Table (Fin 2) (Addr (Ax m)))

def ReadsAt {A : Wire} {m : ℕ} {K : Type} [Field K] [DecidableEq K]
    (g : Gauge K) (F : Fetch A m) (x : A K) (M : Surface m K) (w h : ℕ) : Prop :=
  ∀ (p q : RowAddr A m) (i j : Ax m), Cost g p x i 20 0 → Cost g q x j 20 0 →
    Cost g (F p q) x (M i j) w h

namespace Read
open Surface
variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {m w w' h : ℕ} {g : Gauge K} {x : A K} {M : Surface m K}
    {F : Fetch A m} {L : Code A (Layout m)}

def layout (m : ℕ) : Code A (Layout m) :=
  .tab fun i => .tab fun p => .addr (vector i p)

theorem layout_cost (g : Gauge K) (x : A K) (m : ℕ) :
    Cost g (layout m) x vector (m*8) 0 := by
  have he := Cost.table (p := fun i : Fin m => Code.tab fun p : Fin 2 => .addr (vector i p))
    (v := vector) (fun i => Cost.table (fun p => Cost.addr g x (vector i p)))
  rw [Fintype.card_fin,Fintype.card_fin] at he
  exact he

def dense (p : Code A (Face m)) : Fetch A m := fun i j => .read (.read p i) j

theorem dense_ok {p : Code A (Face m)} (hp : Cost g p x M w h) :
    ReadsAt g (dense p) x M (w+42) h := by
  intro i j _ _ hi hj
  exact ((hp.read hi).read hj).weaken (by omega) (by simp)

theorem weaken (hf : ReadsAt g F x M w h) (hw : w ≤ w') : ReadsAt g F x M w' h :=
  fun p q i j hi hj => (hf p q i j hi hj).weaken hw le_rfl

def address (L : Code A (Layout m)) (i : SiteAddr A m) (p : Fin 2) : RowAddr A m :=
  .atIdx (.read L i) p

theorem address_ok (hL : Cost g L x vector 0 0) {i : SiteAddr A m} {k : Fin m}
    (hi : Cost g i x k 16 0) (p : Fin 2) :
    Cost g (address L i p) x (vector k p) 20 0 :=
  ((hL.read hi).get p).weaken (by decide) (max_le le_rfl le_rfl)

def locate (L : Code A (Layout m)) (σ : Fin 3 → SiteAddr A m) : Ax 3 → RowAddr A m
  | none => .addr none
  | some (i,p) => address L (σ i) p

theorem locate_ok (hL : Cost g L x vector 0 0) {σ : Fin 3 → SiteAddr A m}
    {τ : Fin 3 → Fin m} (hs : ∀ i, Cost g (σ i) x (τ i) 16 0) (p : Ax 3) :
    Cost g (locate L σ p) x (index τ p) 20 0 := by
  rcases p with _ | ⟨i,p⟩
  · exact (Cost.addr g x (none : Ax m)).weaken (by decide) (Nat.zero_le _)
  · exact address_ok hL (hs i) p

def part (F : Fetch A m) (L : Code A (Layout m)) (σ : Fin 3 → SiteAddr A m) :
    Code A (Face 3) :=
  .matrix fun p q => F (locate L σ p) (locate L σ q)

def partW (w : ℕ) := 7*(7*(w+2)+2)

theorem ax_card (m : ℕ) : Fintype.card (Ax m) = m*2+1 := by simp [Ax,Line]

theorem part_ok (hf : ReadsAt g F x M w h) (hL : Cost g L x vector 0 0)
    {σ : Fin 3 → SiteAddr A m} {τ : Fin 3 → Fin m} (hs : ∀ i, Cost g (σ i) x (τ i) 16 0) :
    Cost g (part F L σ) x (M.part τ) (partW w) h := by
  have hh := Cost.matrix (M := M.part τ)
    (p := fun p q => F (locate L σ p) (locate L σ q))
    (fun p q => hf _ _ _ _ (locate_ok hL hs p) (locate_ok hL hs q))
  rw [ax_card] at hh
  exact hh

def chart (F : Fetch A m) (L : Code A (Layout m)) (r i j : SiteAddr A m) : Code A (Face 3) :=
  part F L ![r,i,j]

theorem chart_ok (hf : ReadsAt g F x M w h) (hL : Cost g L x vector 0 0)
    {r i j : SiteAddr A m} {u v t : Fin m} (hr : Cost g r x u 16 0)
    (hi : Cost g i x v 16 0) (hj : Cost g j x t 16 0) :
    Cost g (chart F L r i j) x (M.chart u v t) (partW w) h := by
  apply part_ok hf hL
  intro k
  fin_cases k
  · exact hr
  · exact hi
  · exact hj

end Read
end Rank2.Internal
