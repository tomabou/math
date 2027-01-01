import FastLDMI.Window.Total.Select

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Star Scan Polar Bundle Arbor Motion
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K]
  [Fintype U] [DecidableEq U] {h i j k : V} {B : Matrix V V K}
  {L M : Polar.Change V K} {P : Tier.Book V K} {Y : Tier.Bin V K} {θ : ℤ} {x y : Store V K} {d : Decision V K}
  {u : ℤ} {f g : V → K} {t : Finset V} {z : Trace (H V)}
variable {s : State (H V) K} {c : ℤ} {r : H V → ℕ} {m n : ℕ}
  {v : H V → Option (H V)} 

namespace Total
open Port
variable {m₀ : V → V} {d₀ U₀ J : Finset V}
variable [DecidableEq K] {W W₁ : H V → Record (H V)} {X : Sheet (H V) K}
  {C : Clerk (H V) K} {κ : ℕ}

open DTree Arms.Dag MM Blocking.Emit
variable {a : Papers (H V) K} {E : Data (H V) K} {o : Setup P Y x L t c θ}
  {p : Keys (H V)} {s₀ : State (H V) K} {b : Notebook (H V) K}

def relay (h : Index (H V)) (X : Sheet (H V) K) (e : Bank (H V) K)
    (r : H V → ℕ) (m : ℕ) (C : Clerk (H V) K) (keep : H V → Bool) :=
  let k := Relay.certify h X e.hub r m C.past
  (⟨⟨C,k.value.1,k.value.2,keep⟩,k.cost+steps [.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.jump,.read,.read,.read,.read,.read,.read,.write,.write,.write,.write]⟩ :
      Result (Papers (H V) K))

def credit (κ : ℕ) (E : Data (H V) K) (a : Papers (H V) K) (q : H V → ℤ) :=
  Cost.price κ * Bound.reserve E a.trace a.cache q

def effort (E D : Data (H V) K) (a : Papers (H V) K) :=
  Bound.reopens E D a.clerk a.trace a.keep

def toll (n κ r : ℕ) := fee n κ + 20 + Cost.price κ*(12*(n+1)*r)

private theorem combine {c₀ c₁ n a b v w y z : ℕ}
    (h : c₀ ≤ fee n κ + Cost.price κ*a)
    (k : c₁ ≤ unit κ*(n+1)*(v+1)+20) (s : v+1 ≤ b)
    (t : a+(n+1)*b+w ≤ y+12*(n+1)*z) :
    c₀+c₁+Cost.price κ*w ≤ Cost.price κ*y + toll n κ z := by
  have j : unit κ*(n+1)*(v+1) ≤ Cost.price κ*((n+1)*b) := by
    rw [mul_assoc]
    exact Nat.mul_le_mul (by unfold Cost.price;omega) (Nat.mul_le_mul_left _ s)
  have d := Nat.mul_le_mul_left (Cost.price κ) t
  rw [mul_add,mul_add,mul_add (Cost.price κ) y] at d
  unfold toll
  omega

variable {k : ℕ} {keep : H V → Bool}
  (f₀ : Forecast o E a r κ s₀ s b p d X k)
include f₀

theorem Forecast.pass (h : Index (H V)) (w : Departure x t s P Y L d u c θ)
    (l : ∀ i, r i < m) (b₀ : Function.Injective r)
    (g : ProperMotion P x t d) (a₁ : C.Accurate (stage P.mate x d u) t κ) :
    let y := stage P.mate x d u
    let e := display y t
    let k₀ := relay h X a.clerk.now r m C keep
    let F := k₀.value
    (Compass C F.trace e (display (release y) t) r keep →
      Prepared e (display (release y) t) r κ F) ∧
    (∃ q, Election s e (schedule s r m) (dilate m) r q ∧ F.trace = tie s r m q) ∧
    k + k₀.cost + credit κ e F (augmented y.q (c-u)) ≤
      credit κ E a (augmented x.q c) + toll (Fintype.card (H V)) κ (effort E (display x t) a) := by
  obtain ⟨v₀,e₀⟩ := Relay.certify_ok h (X := X) a₁.past b₀ f₀.result.plays m f₀.result.closed
  have g₀ := after w l g v₀
  have j := Bound.account f₀.prepared.before f₀.result g₀ f₀.prepared.main
  simp only [relay,f₀.prepared.book.now.hub,steps,List.length_nil,List.length_cons,Nat.reduceAdd]
  refine ⟨connect w l b₀ a₁ v₀ f₀.result.pinned,v₀.named,?_⟩
  exact combine f₀.time (Nat.add_le_add_right e₀ _) (by unfold Bound.work;omega) j

end Total

end
end FastLDMI.Gliding
