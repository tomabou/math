import FastLDMI.Leap.Main
import FastLDMI.Tier.Track.Eligible
import FastLDMI.Tier.Clipped
import FastLDMI.Tier.Service.Ready

open Matrix Finset
open LDMI hiding depth
open scoped Matrix
namespace FastLDMI.Small
open Arbor Polar Motion Isle Stability Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {d : Decision V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {W : Type} [Fintype W] [DecidableEq W] {B A n r fee : ℕ} {D : Finset V}

/-- A certificate on the old tree. The equality response is tested
only at positive branches hit by the marked set. -/
inductive Marked (P : Input V K) (D : Finset V) :
    (V → Prop) → V → (V → ℤ) → Matrix V V K → Twig V K → Prop
  | point {s h q L} : Marked P D s h q L .point
  | pair {s h q L R J} : Marked P D s h q L (.pair R J)
  | fork {s h q L l f b M a}
      (ok : Branch P s h q L l f b M)
      (hit : (∃ i ∈ D, s i) → ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V},
        Span s e → Tier.Track.Active (P.tile e q L) (Tier.Sectional.pull e D))
      (kids : ∀ i, s i → Marked P D (region s b.m (b.m i)) (b.m i) b.q M (a (b.m i))) :
      Marked P D s h q L (.fork l f b a)

structure Given (r A : ℕ) (P Q : Input V K) (C D : Finset V)
    (h : V) (x : Store V K) (L : Matrix V V K) : Prop where
  forest : Forest P (inside C) x L
  normal : Tier.Normal r .empty (inside C) x
  root : h ∈ C
  one : ∀ i ∈ C, x.m i = h
  ordinary : ∀ i ∈ C, P.mate i ≠ i
  bound : C.card < r
  raise : Raise P Q (inside C)
  parity : ∀ i ∈ C, (Q.pay i - P.pay i) % 2 = (Q.pay (P.mate i) - P.pay (P.mate i)) % 2
  nonempty : D.Nonempty
  subset : D ⊆ C
  closed : ∀ i ∈ C, P.mate i ∈ D ↔ i ∈ D
  fixed : ∀ i ∈ C, i ∉ D → Q.pay i = P.pay i
  limit : (∑ i ∈ C, (Q.pay i - P.pay i)) ≤ (A : ℤ) * D.card
  marked : Marked P D (inside C) h x.q L (x.nodes h)

abbrev Patch (V W K : Type) := Axis V → Axis W → Finset V → V →
    Store V K → Finset V → (V → V) → (V → ℤ) → (V → ℤ) →
    (W → V → Pulse K) → Pulse (Store V K × Matrix W V K)

def Done (r : ℕ) (P Q : Input V K) (C : Finset V) (x : Store V K)
    (L : Matrix V V K) (E : Matrix W V K) (o : Store V K × Matrix W V K) :=
  Tier.Normal r .empty (inside C) o.1 ∧ ∃ M : Matrix V V K,
    ∀ {U : Type} [Fintype U] [DecidableEq U] {e : U → V}, Span (inside C) e →
      Repaired e (inside C) P Q x o.1 L M ∧
        o.2.submatrix id e = E.submatrix id e * bridge M L e

structure Service (n r A fee : ℕ) (alg : Patch V W K) : Prop where
  run : ∀ (v : Axis V) (w : Axis W) {C D h x P Q L} {E : Matrix W V K}
      {o : W → V → Pulse K}, v.len ≤ n → w.len ≤ 3*n → r^2 ≤ 4*n →
      Given r A P Q C D h x L → (∀ i j, j ∈ C → (o i j).val = E i j ∧ (o i j).time ≤ 200) →
      (alg v w C h x D P.mate P.pay Q.pay o).Ensures (Done r P Q C x L E)
        (fee * (n*C.card+C.card^3)*D.card)


end
end FastLDMI.Small
