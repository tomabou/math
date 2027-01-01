import FastLDMI.Window.Stride.Press

open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Gliding
open Polar Arbor Tier Tier.Sectional Conform
noncomputable section
namespace Stride
open MM Queue Session Arms.Dag Foil Spool
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {i j h k r : V} {C H J : Finset V} {m g : V → V} {q : V → ℤ}
  {l : ℤ} {f : V → K} {P : Book V K} {Y : Tier.Bin V K}
  {A B X Z : Matrix V V K} {M N' L : Polar.Change V K}
  {x y z w o : Store V K} {v : Axis V} {n b e N : ℕ}
  {d : MM.Bank} {ε α : ℝ} {c u : Bool} {R T : V → Prop}
  {a p : Slot V K} {s s' : Live V K}variable {d₀ d₁ : Board V K}

def fall (v : Axis V) (u : Board V K) (h r : V) (l : ℤ) (f : V → K) (o : Store V K) :=
  let y := prepare v u.info h r l f o
  let t := Twin.down v u.stream y.value.shear r y.value.light y.value.plus
  (⟨(⟨y.value.info,t.value⟩,y.value.note),y.cost+t.cost+steps [
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.read,.read,
    .read,.read,.read,.read,.read,.read,.read,.read,.write,.write,
    .write,.write,.write,.write]⟩ : Result (Board V K × Slip V))

def Board.paid (u : Board V K) (n b e : ℕ) := u.stream.paid n b (e+600)

theorem fall_price {a t i j c x y u n b : ℕ} (h : t ≤ 700*(n+1+i*j))
    (w : a+c ≤ u+200*(n+1+i*j)) (z : y+extra n b i j ≤ x) :
    a+(t+c+34)+y+100 ≤ u+x := by
  have r : 5000*(n+1+i*j) ≤ extra n b i j := by
    unfold extra
    exact Nat.mul_le_mul_right _ (by simp)
  omega

theorem fall_ok (u : Gate P Y C h l f d₀.low o)
    (y : Twin.Busy false d₀.low.m R v.len b d₀.stream)
    (a : ∀ i ∈ C, R i) (t : ∀ i, T i → R i ∧ i ∉ C)
    (w : d₀.stream.events.length < 10*(v.len+1)) (j : Alt d₀.low.B)
    (r : V) (e : ℕ) :
    let x := expose d₀.low o C h f
    let z := fall v d₀ h r l f o
    let k := z.value.1
    z.value.2 = ⟨C,h,l,r⟩ ∧ k.low = x ∧
      k.stream.forms = mark d₀.stream.forms r h (strip C f) ∧
      Twin.Event false x.m T v.len b d₀.stream k.stream (Foil.slot false C h (strip C f)) ∧
      d₀.paid v.len b e + z.cost + reserve v.len b x.m + 100 ≤
        k.paid v.len b e + reserve v.len b d₀.low.m := by
  obtain ⟨H,p,q,z⟩ := prepare_ok v u r
  have m : Crown.Major C (expose d₀.low o C h f).m H :=
    p.relabel fun i a j b => by rw [u.lens.names _ a,u.lens.names _ b]
  obtain ⟨_,_,-,n⟩ := u.low
  obtain ⟨ev,main,forms,cost⟩ := Twin.down_ok (Z:=inside C o.B) y (fitting u.peel a t) w
    (sdiff_subset (s:=C) (t:=H)) (Foil.frame n p) r e
  have q' : (prepare v d₀.info h r l f o).value = _ := q
  simp only [fall,q',pressed,steps,List.length_cons,List.length_nil]
  refine ⟨trivial,?_,?_,ev,fall_price z cost (credit u.peel m _ _)⟩
  · change Alt d₀.stream.main at j
    rw [Queue.Slot.both _ j,Row.fall] at main
    exact congrArg (splitAt d₀.info C o).atB main
  rw [forms,Queue.Slot.right_effect,Row.fall]
  rfl

end Stride

end
end FastLDMI.Gliding
