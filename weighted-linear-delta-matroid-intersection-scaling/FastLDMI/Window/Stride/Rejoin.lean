import FastLDMI.Window.Stride.Raise

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Stride
open MM Queue Session Arms.Dag Foil Spool
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m σ : V → V} {q : V → ℤ}
  {l : ℤ} {f g : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}variable {d₀ d₁ : Board V K} {order : List V}

structure Return (v : Axis V) (b : ℕ) (T : V → Prop)
    (C H : Finset V) (h k : V) (l : ℤ) (f g : V → K) (z : Store V K)
    (A : Matrix V V K) (order order' : List V) (d₀ d₁ : Board V K) : Prop where
  fans : Fans (· ∈ C) z.q h f d₀.high.q k g l A
  join : Splice (· ∈ C) k l g d₁.high d₀.high
  contact : d₁.stream.main = Table.inBasis (fan k g) d₀.stream.main
  forms : d₁.stream.forms = d₀.stream.forms * (fan k g)⁻¹
  event : Twin.Event true d₁.high.m T v.len b d₀.stream d₁.stream (Foil.slot true C k g)
  major : Crown.Major C d₀.high.m H
  sorted : order' = OrderTape.sortBy (C \ H) order
  perm : order'.Perm v.indices
  priority : Crown.Ranked order' C d₀.high.m k d₀.high.q g

theorem rejoin_price {c t i j x z n b k : ℕ} (h : t ≤ 400*(n+1)*(b+1))
    (w : k+c ≤ e+700*(b+1)*(n+1+i*j)) (r : z+extra n b i j ≤ x) :
    k+(t+c+33)+z+100 ≤ e+x := by
  unfold extra at r
  ring_nf at h w r; omega

variable [DecidableEq K]

def rejoin (v : Axis V) (u : Board V K) (order : List V) (p : Slip V) :=
  let a := choose v u order p
  let y := raise v u p.zone a.value.1 a.value.2.hub p.len a.value.2.row
  (⟨(y.value,a.value.2.order),a.cost+y.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .write,.write,.write]⟩ : Result (Board V K × List V))

theorem rejoin_ok (s : Peel P Y (· ∈ C) h l f x z) (u : Mirror P Y z d₀.high A)
    (e : d₀.stream.forms r = reading A h f) (p : order.Perm v.indices)
    (y : Twin.Busy true d₀.high.m R v.len b d₀.stream)
    (a : ∀ i ∈ C, R i) (t : ∀ i, T i → R i ∧ i ∉ C)
    (w : d₀.stream.events.length < 10*(v.len+1)) (alt : Alt d₀.stream.main) (fee : ℕ) :
    let o := rejoin v d₀ order ⟨C,h,l,r⟩
    ∃ H k g, Return v b T C H h k l f g z A order o.value.2 d₀ o.value.1 ∧
      d₀.paid v.len b fee + o.cost + reserve v.len b z.m + 100 ≤
        o.value.1.paid v.len b fee + reserve v.len b x.m := by
  obtain ⟨H,m,q,d,j⟩ := choose_ok s u e y.right.hot p
  have m' : Crown.Major C z.m H := m.relabel fun i _ j _ => (u.labels i j).symm
  have n := chosen s u d
  obtain ⟨f₀,h₀,z₀,z₁,ev,cost⟩ := raise_ok s u n m y a t w alt fee
  rw [← h₀] at f₀ ev
  simp only [rejoin,q,steps,List.length_cons,List.length_nil]
  exact ⟨_,_,_,⟨n,f₀,z₀,z₁,ev,m,d.order,d.perm,d.priority⟩,
    rejoin_price j cost (credit s m' _ _)⟩

end Stride

end
end FastLDMI.Gliding
