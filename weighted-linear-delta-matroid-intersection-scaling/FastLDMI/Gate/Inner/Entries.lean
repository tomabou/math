import FastLDMI.Gate.Inner.Total
import FastLDMI.TS2.Flat.Main

/-! # The finite domain of the two partial engine operations -/

open Matrix Finset LDMI Sum
namespace FastLDMI.Gate.Inner
open Polar Arms TS2
noncomputable section
set_option synthInstance.maxSize 2200
set_option maxRecDepth 3200
set_option maxHeartbeats 300000
set_option linter.unusedSectionVars false

variable {V I K : Type} [Fintype V] [DecidableEq V] [Field K]
  {h : V → V} {B : Matrix V V K} {d : Axis V} {X : Site V K}
  {f : V → K} {k m n N : ℕ}

variable [DecidableEq K]

theorem prepare (d : Axis V) (c : Clean h B X.zone) (a : X.Active h B)
    (b : Fintype.card V ≤ 2^k) : Returns (Flat.prepare d h B k) X := by
  obtain ⟨⟨E,m,r⟩,z⟩ := Fetch.builds d c a b
  obtain ⟨_,_,_,g⟩ := z E m r
  exact ⟨⟨E,g⟩,m,r⟩

def Fetches (J : Flat.Api V K) :=
  ∀ i : ℕ, i < J.val.width → Returns J.val.fetch i

theorem fetch {J : Flat.Api V K} {F : TF.Book V K n} {l : ℕ}
    (g : TF.Good J.val F l) : Fetches J := by
  intro i e
  rw [g.size] at e
  exact g.exists_fetch ⟨i,e⟩

/-- These are the actual operands of Flat.push: the site from the survey
and the API returned by its preparation, before the emit loop. -/
structure Prepared (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (X : Site V K) :
    Prop where
  clean : Clean h B X.zone
  active : X.Active h B
  size : Fintype.card V ≤ 2^k
  built : Returns (Flat.prepare d h B k) X
  book : ∃ n, ∃ F : TF.Book V K n, F.Rule h B X ∧
    TF.Good (Flat.init d h B k X).val.val F (TF.rate k)
  reads : Fetches (Flat.init d h B k X).val

theorem prepared (d : Axis V) (c : Clean h B X.zone) (a : X.Active h B)
    (b : Fintype.card V ≤ 2^k) : Prepared d h B k X := by
  obtain ⟨r,_,_⟩ := Flat.init_ok d c a b
  refine ⟨c,a,b,prepare d c a b,r,?_⟩
  obtain ⟨_,_,_,z⟩ := r
  exact fetch z

structure Entries (d : Axis V) (h : V → V) (B : Matrix V V K) (k : ℕ) (f : V → K) :
    Prop where
  source : Returns (Flat.survey d h B) f
  each : ∀ X ∈ (Flat.pour d h B f).val, Prepared d h B k X

theorem entries (d : Axis V) (f : V → K) (c : Clean h B univ)
    (b : Fintype.card V ≤ 2^k) : Entries d h B k f := by
  obtain ⟨⟨_,g⟩,_⟩ := Flat.pour_ok d f c
  refine ⟨survey _ _ _ _,?_⟩
  intro X e
  obtain ⟨a,p,_⟩ := g.march.member e
  exact prepared d (c.restrict p a.whole) a b

end
end FastLDMI.Gate.Inner
