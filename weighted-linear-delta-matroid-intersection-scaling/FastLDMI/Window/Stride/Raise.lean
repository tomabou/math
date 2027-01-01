import FastLDMI.Window.Stride.Select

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

def raise (v : Axis V) (u : Board V K) (C J : Finset V) (k : V) (l : ℤ) (g : V → K) :=
  let B := pack v C J (readLive C u.info.m u.stream.contact)
  let p := stitch v u.info C k l g B.value
  let a := shear v true C k g
  let j := Twin.up v u.stream a.value
  (⟨⟨p.value,j.value⟩,B.cost+p.cost+a.cost+j.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.write,.write,.write,.write]⟩ : Result (Board V K))

theorem raise_price {a j m r t u o : ℕ} (p : a ≤ (300+2*(70*(b+1)))*(n+1+j*m))
    (q : r ≤ 70*(n+1)) (z : t ≤ 19+n*16) (w : u+o ≤ e+19) :
    u+(a+r+t+o+48) ≤ e+700*(b+1)*(n+1+j*m) := by
  ring_nf at p ⊢
  omega

theorem raise_ok (s : Peel P Y (· ∈ C) h l f x z) (u : Mirror P Y z d₀.high A)
    (j : Fans (· ∈ C) z.q h f d₀.high.q k g l A) (p : Crown.Major C d₀.high.m H)
    (y : Twin.Busy true d₀.high.m R v.len b d₀.stream)
    (a : ∀ i ∈ C, R i) (t : ∀ i, T i → R i ∧ i ∉ C)
    (w : d₀.stream.events.length < 10*(v.len+1)) (alt : Alt d₀.stream.main) (e : ℕ) :
    let o := raise v d₀ C (C \ H) k l g
    let D := o.value
    let y' := hide d₀.high C k l g d₀.stream.main
    Splice (· ∈ C) k l g y' d₀.high ∧ D.high = y' ∧
      D.stream.main = Table.inBasis (fan k g) d₀.stream.main ∧
      D.stream.forms = d₀.stream.forms * (fan k g)⁻¹ ∧
      Twin.Event true y'.m T v.len b d₀.stream D.stream (Foil.slot true C k g) ∧
      d₀.paid v.len b e + o.cost ≤ D.paid v.len b e +
        700*(b+1)*(v.len+1+C.card*(C \ H).card) := by
  have n : Join C k g d₀.high d₀.stream.main :=
    ⟨j.right,u.closed s.closed,u.fixed,j.new_support,rfl⟩
  have row : Row C k g := ⟨j.right,j.valid.unit,j.new_support⟩
  obtain ⟨_,_,-,m⟩ := s.valid
  have m' := u.cache s.closed m
  have f' : Rack.Frame C (C \ H) (inside C d₀.high.B) := Foil.frame m' p
  obtain ⟨q,z'⟩ := pack_live (m:=d₀.info.m) y.left.hot f'
  obtain ⟨i,ii⟩ := stitch_ok v d₀.info C k l g (inside C (remainder d₀.info.m d₀.stream.main))
  obtain ⟨l',t'⟩ := shear_ok v true C k g
  obtain ⟨ev,h₀,h₁,w'⟩ := Twin.up_ok y (raising n j.valid.unit l a t) w e
  change (pack v C (C \ H) (readLive C d₀.info.m d₀.stream.contact)).value =
    inside C (remainder d₀.info.m d₀.stream.main) at q
  rw [row.high alt] at h₀
  rw [Queue.Slot.right_effect,row.ascending] at h₁
  simp only [raise,q,i,l',steps,List.length_cons,List.length_nil]
  exact ⟨n.splice l,congrArg (joinAt d₀.info C k l g (inside C d₀.high.B)).mask h₀,
    h₀,h₁,ev,raise_price z' ii t' w'⟩

end Stride

end
end FastLDMI.Gliding
