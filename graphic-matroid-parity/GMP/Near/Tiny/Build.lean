import GMP.Near.Tiny.Directory

/-!
# Physical table of packed masks and cut positions
-/

namespace GMP.Near.Tiny

open GMP.Near.Micro GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

structure Planned (k : ℕ) (y : Bins.Feed) (z : Bins.Depot) (p : Plan) : Prop where
  index : ∃ s, Short.Indexed s k p.1.1 y z p.2.1

variable {k u : ℕ} {p : Plan} {y : Bins.Feed} {z : Bins.Depot}
    {U : Short.Menu} {E : Type}

theorem Planned.known (h : Planned k y z p) (hu : u < owners p) : Known k y z (p,u) :=
  ⟨h.index,hu.trans_eq h.index.choose_spec.chart.size⟩

def PreparedCuts (k : ℕ) (p : Plan) (a : Array ℕ) :=
  ∀ u < owners p, Compressed k (p,u) (load a u)

theorem buildCuts_spec (k : ℕ) : ∃ C H, ∀ y z p, Planned k y z p →
    let r := buildCuts k p
    PreparedCuts k p r.1 ∧ r.2 ≤ C+owners p*(H*(p.1.2*4+1)+7) := by
  obtain ⟨C,l⟩ := Short.produce_spec 0 ownerFormula (cutScan k).run
  obtain ⟨H,b⟩ := (cutScan k).bound
  refine ⟨C,H,?_⟩
  intro y z p h
  have price (u) (hu : u < owners p) :
      Compressed k (p,u) ((cutScan k).run (p,u)).1 ∧
        ((cutScan k).run (p,u)).2 ≤ H*(p.1.2*4+1) := by
    rw [(cutScan k).value]
    exact ⟨cutWord_spec (h.known hu),b (p,u)⟩
  obtain ⟨ok,t⟩ := l p _ _ price
  refine ⟨?_,t⟩
  intro u hu
  obtain ⟨v,eq,yes⟩ := ok.cell u hu
  rw [load,buildCuts,eq,Option.getD_some]
  exact yes

def PreparedMasks (k : ℕ) (p : Plan) (U : Short.Menu) (a : Array ℕ) :=
  ∀ u < owners p, ∀ l < U.copies, Answers k (p,u) U l (load a (u*U.copies+l))

theorem prepare_masks {a : Array ℕ}
    (h : Short.Written a (owners p*U.copies)
      (fun i => Answers k (p,i/U.copies) U (i%U.copies))) : PreparedMasks k p U a := by
  intro u hu l hl
  obtain ⟨v,eq,ok⟩ := h.cell _ (Micro.Guide.code_lt hl hu)
  simp only [Micro.Guide.code_div _ hl,Micro.Guide.code_mod _ hl] at ok
  rw [load,eq,Option.getD_some]
  exact ok

theorem buildMasks_spec (k : ℕ) (g : Bins.Gate E) : ∃ C H Q, ∀ y z p U S P e,
    Planned k y z p → Short.Menu.Tests U (Bins.file z) S g P → S.valid e →
    let r := buildMasks k g ((e,p),U.copies)
    PreparedMasks k p U r.1 ∧ r.2 ≤ C+owners p*U.copies*
      (Q+(H+cells p.1*(P+H))+1+7) := by
  obtain ⟨H,time⟩ := corrector_spec k g
  obtain ⟨C,l⟩ := Short.produce_spec 0 (numFormula E) (applyAt k g)
  obtain ⟨Q,b⟩ := (locationFormula E).bounded
  refine ⟨C,H,Q,?_⟩
  intro y z p U S P e h test valid
  let v : Batch E := ((e,p),U.copies)
  have price (i) (hi : i < owners p*U.copies) :
      Answers k (p,i/U.copies) U (i%U.copies) (applyAt k g (v,i)).1 ∧
      (applyAt k g (v,i)).2 ≤ Q+(H+cells p.1*(P+H))+1 := by
    have pos : 0 < U.copies := Nat.pos_of_ne_zero fun eq => by simp [eq] at hi
    have hu := (Nat.div_lt_iff_lt_mul pos).mpr hi
    obtain ⟨yes,cost⟩ := time y z _ U S P e _ (h.known hu) test valid (Nat.mod_lt i pos)
    simp only [applyAt,Cost.bind,(locationFormula E).value,location,v]
    exact ⟨yes,Nat.add_le_add_right (Nat.add_le_add (b (v,i)) cost) _⟩
  obtain ⟨ok,t⟩ := l v _ _ price
  exact ⟨prepare_masks ok,t⟩

end GMP.Near.Tiny
