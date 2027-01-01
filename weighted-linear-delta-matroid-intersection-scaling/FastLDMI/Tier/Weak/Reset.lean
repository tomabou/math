import FastLDMI.Tier.Weak.Arrange

/-! # Changing all singleton prices while retaining every paired component -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Weak
open Polar Bundle Arbor Motion Port Sectional Gliding.Weak
noncomputable section
variable {V U W K : Type} [DecidableEq V] [Fintype V] [Field K]
    [DecidableEq W] [Fintype W] [DecidableEq U] [Fintype U]
    {P Q : Book V K} {Y Z : Bin V K} {L M N : Polar.Change V K}
    {X A B : Matrix V V K} {x y : Store V K} {c d : V → Prop} {h i j : V}
    {q p : V → ℤ} {e : U → V} {C D J : Finset V}
    {m n a b : ℕ}


variable {δ : ℤ} {t r : Finset V} {g : V → V} {alg : Algorithm V K} {κ : ℕ}

variable {z : Store V K} {R : Matrix V V K} {f u : Action V K}

variable {σ τ : V → V}


def set (x : Store V K) (q : V → ℤ) (B : Matrix V V K) : Store V K :=
  ⟨⟨x.m,q,B⟩,x.nodes⟩

theorem fixed_point {v : Twig V K} (s : Stored P Y c h q L v)
    (d : P.mate h = h) (p : V → ℤ) : Stored P Y c h p L v := by
  cases s with
  | point a b => exact .point a b
  | pair a b => exact (b.ne d.symm).elim
  | fork a _ | held a _ => exact (a.ordinary _ a.center d).elim

theorem reset_stored (s : Cache P Y All x L)
    (r : ∀ i, P.mate i ≠ i → q i = x.q i) (i : V) :
    Stored P Y (region All x.m (x.m i)) (x.m i) q L (x.nodes (x.m i)) := by
  have a := s.stored i trivial
  by_cases p : P.mate (x.m i) = x.m i
  · exact fixed_point a p _
  refine a.congr rfl ⟨?_,fun _ _ _ _ => rfl⟩
  intro j t
  apply r
  intro u
  have k : j = x.m i := a.face.isolated j t u _ a.face.center
  exact p (k ▸ u)

theorem reset (s : Cache P Y All x L)
    (r : ∀ i, P.mate i ≠ i → q i = x.q i)
    (a : Alt B) (b : Between x.m B) (k : Respects (-q) q B) :
    Cache P Y All (set x q B) L := by
  refine ⟨⟨s.fixed,fun i _ => (reset_stored s r i).face,s.block,fun _ _ _ _ z => k z,
    fun i j _ _ => a.skew i j,fun i _ => a.diag i,?_⟩,fun i _ => reset_stored s r i⟩
  exact fun i j _ _ z e => z (b i j e)

def tag (σ : V → V) (i : V) : Option V := if σ i = i then some i else none

theorem put_away (s : Cache P Y All x L) : Grouped (tag P.mate) L := by
  intro i j n
  have u := s.block _ _ trivial trivial n
  by_cases a : P.mate (slot i) = slot i
  · exact congrArg (tag P.mate) (s.isolated trivial a trivial u.symm).symm
  have b : P.mate (slot j) ≠ slot j := fun p => a (by
    have t := s.isolated trivial p trivial u
    rw [t,p])
  change tag P.mate (slot i) = tag P.mate (slot j)
  rw [tag,tag,if_neg a,if_neg b]

theorem unit (s : Cache P Y All x L) : IsUnit L.det := by
  have t := (s.toSheet.iso (Span.all V)).unit
  rwa [block_id] at t

end
end FastLDMI.Tier.Weak
