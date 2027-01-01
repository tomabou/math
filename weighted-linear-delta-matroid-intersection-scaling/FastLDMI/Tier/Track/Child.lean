import FastLDMI.Tier.Track.Price

/-! # At a one-child event the next hub inherits one of the two prices -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Track
open Polar Bundle
noncomputable section

variable {V I K : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I] [Field K]
    {P R : Rep V K} {u : Polar.H V → K} {v r : V → K} {h i j : V}
    {J D : Finset V} {T S : Polar.Table V K} {A : Polar.Change V K} {k : V} {l : ℤ}
    {q p : V → ℤ} {B : Matrix V V K} {f : V → K} {g : V → I}

theorem term (a : On (fuse h (exactRow q h f) B * R) u) (n : pos u h ≠ 0) :
    ∃ w i, On R w ∧ pos w i ≠ 0 ∧ q h = q i := by
  obtain ⟨v,rfl⟩ := a
  rw [← mulVec_mulVec,fuse,← mulVec_mulVec,basis_mv,slide_mv] at n
  change (fan h (exactRow q h f) *ᵥ pos (R *ᵥ v)) h ≠ 0 at n
  rw [fan_mv,if_pos rfl,dotProduct] at n
  by_contra e
  apply n
  apply sum_eq_zero
  intro i _
  by_cases d : q h = q i
  · apply mul_eq_zero.mpr
    exact Or.inr (by by_contra y; exact e ⟨_,_,⟨v,rfl⟩,y,d⟩)
  simp [exactRow,d]

theorem Active.prior (a : Active ((T.act (fuse h f B)).rise h l) J)
    (o : T.Ordinary) (j : T.legal J) (d : 0 < l)
    (c : Ready T.q h f) (b : Alt B) (p : Respects (-T.q) T.q B) :
    ∃ R u i, T.Exact J R ∧ On R u ∧ pos u i ≠ 0 ∧ T.q h = T.q i := by
  have w := fuse_price c b p
  obtain ⟨P,u,t,x,n⟩ := a.bottom (o.act (fuse_count c.unit b) w) j d
  obtain ⟨R,y,z⟩ := o.toSafe.unact t w
  rw [fuse_lead c b p] at z
  obtain ⟨v,i,r,s,e⟩ := term (z.of_on x) n
  exact ⟨_,_,_,y,r,s,e⟩

variable {X : Polar.Table.Tables g K} {c : Heads g} {o : I}

theorem Active.inherit (a : Active ((Polar.Table.node g X B h f).rise h l) J)
    (k : ∀ i, (X i).Good (c i)) (j : (Polar.Table.join g X).legal J)
    (d : 0 < l) (e : Ready (Polar.Table.join g X).q h f)
    (b : Alt B) (p : Respects (-(Polar.Table.join g X).q) (Polar.Table.join g X).q B)
    (r : ∀ i, i ≠ o → (X i).Exact (cut g i J) (graph ∅ 0)) :
    let y := (Polar.Table.join g X).q h
    let z := (X o).q (c o)
    y = z ∨ y = (X o).fee (cut g o J) - z := by
  have ord := Polar.Table.ordinary_join (fun i => (k i).toOrdinary)
  obtain ⟨P,u,i,z,x,n,t⟩ := a.prior ord j d e b p
  obtain ⟨R,y,w⟩ := Polar.Table.split_tight (fun i => (k i).toSafe) j z
  have m := (Bundle.on_iff g R _).mp (w.of_on x) (g i)
  let aᵢ : Polar.Part g (g i) := ⟨i,rfl⟩
  have n' : pos (atH g (g i) u) aᵢ ≠ 0 := n
  have v : g i = o := by
    by_contra d
    exact Armed.of_pos m n' (Polar.Layer.unique (y _) (r _ d))
  subst o
  dsimp only
  rw [t]
  rcases prices (k _) (j _) (y _) m n' with q|q
  · exact Or.inl (congrArg (X (g i)).q q)
  exact Or.inr q


end
end FastLDMI.Tier.Track
