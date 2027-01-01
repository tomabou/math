import FastLDMI.Armed.Transfer

open Matrix Finset Sum
open LDMI hiding depth
open scoped Matrix symmDiff
namespace FastLDMI.Armed
open Arbor Polar Rise
noncomputable section
variable {V K U : Type} [Fintype V] [DecidableEq V] [Field K] [Fintype U] [DecidableEq U]
  {C : Finset V} {P Q : Input V K} {h i j : V} {e : U → V}
  {L M N : Matrix V V K} {q : V → ℤ} {f : V → K} {l p : ℤ}
  {x y : Store V K} {b : Bed V K} {a : V → Twig V K} {u : ℤ} {m : V → V}
variable {D J : Finset V} {R S : Rep V K} {T : Table V K} {r s : U} {A : Matrix V V K}

def PairOn (T : Table V K) (J : Finset V) (i j : V) :=
  j ≠ i ∧ Shows (T.state J) (pattern j i)

theorem PairOn.nonneg (d : PairOn T J i j) (a : T.Safe) (u : T.legal J) :
    T.q i + T.q j ≤ T.fee J := by
  have w := a.estimate u d.2
  rw [pattern_bill d.1] at w; omega

theorem exact_pair (a : T.Good h) (g : T.legal J) (v : Tier.Track.Active T J) :
    ∃ i, PairOn T J h i ∧ T.fee J = T.q h + T.q i := by
  obtain ⟨S,w,b⟩ := v
  obtain ⟨f,t⟩ := a.full.lines S ⟨J,g,w⟩
  obtain ⟨i,n,p⟩ := b.arm w.plane t
  obtain ⟨u,z⟩ := (Layer.test w _).mp (Tier.Track.pattern_show w.plane t p)
  rw [score_eq,Table.cap,pattern_bill n] at z
  exact ⟨i,⟨n,u⟩,by omega⟩

theorem moved {T' : Table V K} (m : Transfer T T' A p)
    (a : T.legal J) (g : PairOn T J i j) :
    ∃ x y, PairOn T' J x y ∧ T'.fee J - (T'.q x + T'.q y) ≤ T.fee J - (T.q i + T.q j) + p := by
  have d := m.choices J a
  have b : Polar.basis A⁻¹ * T'.state J = T.state J := by
    rw [Table.state,m.change,← Matrix.mul_assoc,← Matrix.mul_assoc,basis_mul,nonsing_inv_mul _ m.unit,
      basis_one,Matrix.one_mul]; rfl
  have w := g.2
  rw [← b] at w
  obtain ⟨x,y,n,u,v,e⟩ := transfer (m.safe.plane J) (m.safe.even d.1)
    (isUnit_nonsing_inv_det _ m.unit) g.1 w
  have := m.compare u
  have := m.compare v
  exact ⟨x,y,⟨n,e⟩,by have := d.2; omega⟩

open Tier.Sectional
def Eyes (P : Input V K) (D : Finset V) (e : U → V) (q : V → ℤ) (L : Matrix V V K)
    (r s : U) := PairOn (P.tile e q L) (pull e D) r s

def fee (P : Input V K) (D : Finset V) (e : U → V) :=
  cost (P.pay ∘ e) (pull e D)
def loss (P : Input V K) (D : Finset V) (e : U → V) (q : V → ℤ) (r s : U) :=
  fee P D e - (q (e r)+q (e s))

theorem legal (t : Surface P (Isle.inside C) b L) (v : Span (Isle.inside C) e)
    (n : ∀ i ∈ C, P.mate i ≠ i) (k : ∀ i ∈ C, P.mate i ∈ D ↔ i ∈ D) :
    P.paired e (pull e D) := by
  intro i x
  obtain ⟨j,d⟩ := v.fill _ (t.mate (v.mem i))
  exact ⟨j,(mem_pull ..).mpr (by rw [d]; exact (k _ (v.mem i)).mpr ((mem_pull ..).mp x)),
    d,fun g => n _ (v.mem i) (d.symm.trans (congrArg e g.symm))⟩

theorem Eyes.nonneg (z : Eyes P D e q L r s) (a : (P.tile e q L).Safe)
    (b : P.paired e (pull e D)) : 0 ≤ loss P D e q r s :=
  sub_nonneg.mpr (PairOn.nonneg z a b)

theorem recent (v : Span (Isle.inside C) e) (a : Raise P Q (Isle.inside C))
    (g : Repaired e (Isle.inside C) P Q x y L M)
    (p : P.paired e (pull e D)) (w : Eyes P D e x.q L r s) :
    ∃ r' s', Eyes Q D e y.q M r' s' ∧
      loss Q D e y.q r' s' ≤ loss P D e x.q r s + Small.extra P Q C := by
  rw [← Small.increase_eq _ _ v]
  exact moved (a.transfer v (g.old.unit v) g.new.toSurface g.above.above) p w


end
end FastLDMI.Armed
