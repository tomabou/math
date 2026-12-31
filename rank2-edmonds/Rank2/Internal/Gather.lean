import Rank2.Internal.Yields

/-! Restrict a bordered surface to any fixed collection of sites,
provided by dynamic addresses. The cost is quadratic in the number
of sites read, regardless of the ambient dimension. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal
open Surface Bundle

variable {A : Wire} {K : Type} [Field K] [DecidableEq K]
    {m k d w h c H : ℕ} {g : Gauge K} {x : A K}
    {a : Left m K} {C : Mid m K} {b : Right m K}
    {F : Fetch A m} {L : Code A (Layout m)}
    {σ : Fin k → SiteAddr A m} {τ : Fin k → Fin m} {M : Surface m K}
    {p : Code A (Point d)} {z : Fin d → K} {u : Fin k → K}

def Addresses (g : Gauge K) (σ : Fin k → SiteAddr A m) (x : A K) (τ : Fin k → Fin m) :=
  ∀ i, Cost g (σ i) x (τ i) 16 0

namespace Read

def line (L : Code A (Layout m)) (σ : Fin k → SiteAddr A m) (i : Line k) :=
  address L (σ i.1) i.2

def data (F : Fetch A m) (L : Code A (Layout m)) (σ : Fin k → SiteAddr A m) :
    Code A (Instance k) :=
  .pair (.matrix fun _ j => F (.addr none) (line L σ j))
    (.pair (.matrix fun i j => F (line L σ i) (line L σ j))
      (.matrix fun i _ => F (line L σ i) (.addr none)))

def dataW (k w : ℕ) :=
  Code.matCost 1 (k*2) w + (Code.matCost (k*2) (k*2) w + Code.matCost (k*2) 1 w)

theorem data_ok (hf : ReadsAt g F x M w h) (hL : Cost g L x vector 0 0)
    (hs : Addresses g σ x τ) :
    Cost g (data F L σ) x (subL τ M.lhs, subB τ M.mid, subR τ M.rhs) (dataW k w) h := by
  have hs' (i : Line k) : Cost g (line L σ i) x (some (atLine τ i)) 20 0 :=
    address_ok hL (hs i.1) i.2
  have hn := (Cost.addr g x (none : Ax m)).weaken (by decide : 1 ≤ 20) le_rfl
  have ha := Cost.matrix (M := subL τ M.lhs)
    (p := fun _ j => F (.addr none) (line L σ j)) (fun _ j => hf _ _ _ _ hn (hs' j))
  have hC := Cost.matrix (M := subB τ M.mid)
    (p := fun i j => F (line L σ i) (line L σ j)) (fun i j => hf _ _ _ _ (hs' i) (hs' j))
  have hb := Cost.matrix (M := subR τ M.rhs)
    (p := fun i _ => F (line L σ i) (.addr none)) (fun i _ => hf _ _ _ _ (hs' i) hn)
  have hr := ha.pair (hC.pair hb)
  rw [max_self,max_self,Book.line_card,Fintype.card_unit] at hr
  exact hr

def six (p : Code A (Point d)) (hd : 6 ≤ d) : Code A (Point 6) :=
  .tab fun i => p.atIdx (i.castLE hd)

theorem six_ok (hp : Cost g p x z 0 c) (hd : 6 ≤ d) :
    Cost g (six p hd) x (z ∘ Fin.castLE hd) 24 c := by
  have hr := Cost.table (p := fun i : Fin 6 => p.atIdx (i.castLE hd))
    (v := z ∘ Fin.castLE hd) (fun i => hp.get (i.castLE hd))
  rw [Fintype.card_fin] at hr
  exact hr

omit [Field K] [DecidableEq K] in
theorem six_inj (hz : Function.Injective z) (hd : 6 ≤ d) :
    Function.Injective (z ∘ Fin.castLE hd) :=
  hz.comp (Fin.castLE_injective hd)

def scatterOne (σ : Fin k → SiteAddr A m) (p : Code A (Point k)) (i : Fin m) (r : Fin k) :=
  Code.cond (.seq (.pair (σ r) (.addr i)) (Bridge.Scene.same m))
    (p.atIdx r) (.lit false)

def scatter (σ : Fin k → SiteAddr A m) (p : Code A (Point k)) : Code A (Point m) :=
  .tab fun i => .sumList (scatterOne σ p i) (Merge.Formula.indices (Fin k))

theorem scatterOne_ok {p : Code A (Point k)} (hs : Addresses g σ x τ) (hp : Cost g p x u w h)
    (i : Fin m) (r : Fin k) :
    Cost g (scatterOne σ p i r) x (if τ r = i then u r else 0) (w+32) (h+12) := by
  have h₁ := ((hs r).pair (Cost.addr g x i)).fixed (Bridge.Scene.same m)
  rw [Bridge.Scene.same_eq] at h₁
  have h₂ : Cost g (.seq (.pair (σ r) (.addr i)) (Bridge.Scene.same m))
      x (decide (τ r = i)) 29 12 := h₁
  have h₃ : Cost g (if decide (τ r = i) then p.atIdx r else .lit false)
      x (if τ r = i then u r else 0) (w+2) (h+2) := by
    by_cases he : τ r = i
    · simpa only [he,decide_true,ite_true] using (hp.get r).weaken le_rfl (Nat.le_add_right h 2)
    · simpa only [he,decide_false,Bool.false_eq_true,ite_false] using
        (Cost.lit g x false).weaken (by omega : 1 ≤ w+2) (by omega : 2 ≤ h+2)
  exact (Cost.cond h₂ h₃).weaken (by omega) (by omega)

def scatterW (m k w : ℕ) := m*(k*(w+32+1)+1+2)
def scatterH (k h : ℕ) := k*(h+12+3)+2

theorem scatter_ok {p : Code A (Point k)} (hs : Addresses g σ x τ) (hp : Cost g p x u w h) :
    Cost g (scatter σ p) x (extend τ u) (scatterW m k w) (scatterH k h) := by
  have ht := Cost.table (p := fun i => Code.sumList (scatterOne σ p i) (Merge.Formula.indices (Fin k)))
    (v := extend τ u) (fun i => Cost.orderedSum (a := fun r => if τ r = i then u r else 0)
      (scatterOne_ok hs hp i))
  rw [Fintype.card_fin,Fintype.card_fin] at ht
  exact ht

end Read
end Rank2.Internal
