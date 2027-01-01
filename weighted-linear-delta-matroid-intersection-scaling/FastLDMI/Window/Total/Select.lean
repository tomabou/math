import FastLDMI.Window.Total.Valid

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

/-! # Executing one scan in a common movement -/

def pick (v : Index V) (h : Index (H V)) (t : Finset V) (q : V → ℤ) (c : ℤ)
    (a : Papers (H V) K) (r : H V → ℕ) :=
  let u := h.fill 0 (fun i => (⟨augmented q c i,steps [
    .read,.jump,.read,.read,.read,.add,.write]⟩ : Result ℤ))
  let p := addresses h u.value
  let k := sweep h a.clerk a.trace p.value a.cache r a.keep
  let d := Relay.choose v t k.value.desk a.clerk.now
  (⟨(d.value,k.value),u.cost+p.cost+k.cost+d.cost+steps [.read,.read,.read,.jump,
    .read,.read,.read,.jump,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.jump,.read,.read,.read,.read,.read,.read,.jump,.read,.read,.read,
    .write]⟩ : Result (Decision V K × Sheet (H V) K))

def report (D : Data (H V) K) (q : H V → ℤ) (a : Papers (H V) K)
    (s₀ s : State (H V) K) (b : Notebook (H V) K) :=
  Cost.span a.clerk a.trace D q s₀ s (headCut a.clerk b a.keep a.cache)

def fee (n κ : ℕ) := 2*setupT n + 1000*(κ+1)*(n+1)

structure Forecast (o : Setup P Y x L t c θ) (E : Data (H V) K)
    (a : Papers (H V) K) (r : H V → ℕ) (κ : ℕ) (s₀ s : State (H V) K)
    (b : Notebook (H V) K) (p : Keys (H V)) (d : Decision V K) (X : Sheet (H V) K)
    (k : ℕ) : Prop where
  prepared : Prepared E (display x t) r κ a
  result : Checkpoint a.clerk a.trace E o.model (augmented x.q c) c p κ s₀ s b
    a.cache r a.keep X
  valid : o.Selected d s
  time : k ≤ fee (Fintype.card (H V)) κ +
    Cost.price κ * report (display x t) (augmented x.q c) a s₀ s b

private theorem limit {u p k d n m j : ℕ}
    (a : m ≤ n) (f : u ≤ 8+(7+7)*n) (l : p ≤ setupT n)
    (x : k ≤ setupT n+j) (y : d ≤ 26+(145+4*κ)*m) :
    u+p+k+d+31 ≤ fee n κ+j := by
  have z := y.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ a) _)
  unfold fee
  simp only [add_mul,mul_add,mul_one,mul_assoc,one_mul] at z ⊢
  omega

theorem pick_ok (v : Index V) (h : Index (H V)) (o : Setup P Y x L t c θ)
    (j : Prepared E (display x t) r κ a) :
    let f := pick v h t x.q c a r
    ∃ s₀ s b p, Forecast o E a r κ s₀ s b p f.value.1 f.value.2 f.cost := by
  obtain ⟨g,w⟩ := h.fill_spec (0:ℤ) (fun i => ⟨augmented x.q c i,7⟩)
    (augmented x.q c) (fun _ => rfl) (n := 7) (fun _ => le_rfl)
  obtain ⟨z,y⟩ := addresses_ok h (augmented x.q c)
  rw [h.length] at w y
  obtain ⟨s₀,s,b,k,_,_,u⟩ := sweep_ok h j.book o.input.priced z o.input.base.proper.facts
    j.before.archive j.compass (le_refl _) (Cost.widths _ _)
  have t₀ := u.trans (Cost.today k j.draft _)
  obtain ⟨p,d⟩ := Relay.choose_ok v j.book.now k.plays
  refine ⟨s₀,s,b,(addresses h (augmented x.q c)).value,?_⟩
  simp only [pick,steps,List.length_cons,List.length_nil,Nat.reduceAdd]
  change (h.fill 0 (fun i => (⟨augmented x.q c i,7⟩ : Result ℤ))).value = _ at g
  rw [g]
  exact ⟨j,k,⟨by rw [p];exact o.chosen k.context k.closed,k.closed,p⟩,
    limit (by simp [H]) w y t₀ d⟩

end Total

end
end FastLDMI.Gliding
