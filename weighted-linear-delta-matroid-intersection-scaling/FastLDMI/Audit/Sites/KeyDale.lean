import FastLDMI.Audit.Sites.KeyCompile

/-!
Top-level simulation of `Dale.compute`. There is no presupposed stack
of ordered lists. The first branch computes the list sent to the global
survey. The survey generates the site's dual-purpose lists and masks.
Each successor step receives these handles and builds its own local
lists within the same charge. The conclusion equates the entire
returned folio and total elapsed time.
-/

open Matrix Finset LDMI
namespace FastLDMI.Audit.Sites
open Arms Arms.Dag Arms.Coordinates

variable {V K : Type} [DecidableEq V] [Field K] {d : Axis V}
    {s u : Finset V} {h : V → V} {B : Matrix V V K} {f : V → K}
    {n k j m : ℕ}

open Arms.TJ
noncomputable section

variable {U : Type} [DecidableEq U] [Fintype V] [DecidableEq K]
    {C : Crag.Context U V K} {p : V} {X : Card V K} {r : List V}
    {q : V → V} {Q : V → ℤ} {z : Audit.Sparse.Buffer V}
    {Y : Crag.Folio U V K} {w : Axis U}

variable [Fintype U]

inductive DaleKeys (z : Audit.Sparse.Buffer V) (w : Axis U) (d : Axis V)
    (C : Crag.Context U V K) (f : V → K) (q : V → V) (p : V) (r : List V) (k : ℕ) :
    Crag.Folio U V K → ℕ → Prop
  | run {b l P xs n Y t} :
      b = Pulse.bit C.star p →
      l = Pulse.test b.val (fun _ => Pulse.cons p C.arms) (fun _ => Pulse.ref []) →
      GaleKeys z d l.val r C.hub C.form univ f P xs n →
      CompileKeys z w d C q p r k P Y t →
      DaleKeys z w d C f q p r k Y (b.time+1+(l.time+1+(1+n))+1+t)

theorem DaleKeys.exact (x : Dale.Input C f q p r Q k)
    (u : DaleKeys z w d C f q p r k Y m) :
    let y := Dale.compute w d C f q p r k
    y.val = Y ∧ y.time = m := by
  cases u with
  | @run b l P xs n Y t i j g c =>
    subst b l
    rw [Dale.initCase] at g
    obtain ⟨e,v⟩ := g.exact
    obtain ⟨a,_,w,z⟩ := dale_receipt x e
    obtain ⟨f,r⟩ := c.exact v a
    simp only [Dale.compute,Dale.useAll,Pulse.bind_val,Pulse.bind_time,w,z,
      ← compile_exact,f,r]
    exact ⟨trivial,rfl⟩

theorem dale_keys_exists (z : Audit.Sparse.Buffer V) (w : Axis U) (d : Axis V)
    (x : Dale.Input C f q p r Q k) :
    ∃ Y m, DaleKeys z w d C f q p r k Y m := by
  obtain ⟨_,_,_,y,_,_,_⟩ := dale w d x
  obtain ⟨P,g,rfl⟩ := gale_keys z y
  obtain ⟨a,c,_,_⟩ := dale_receipt x y
  obtain ⟨Y,m,r⟩ := compile_keys z w g.exact.2 a c
  rw [← Dale.initCase C p] at g
  exact ⟨_,_,.run rfl rfl g r⟩

theorem dale_keys_iff (z : Audit.Sparse.Buffer V) (x : Dale.Input C f q p r Q k) :
    DaleKeys z w d C f q p r k Y m ↔
      (Dale.compute w d C f q p r k).val = Y ∧ (Dale.compute w d C f q p r k).time = m := by
  constructor
  · exact DaleKeys.exact x
  rintro ⟨rfl,rfl⟩
  obtain ⟨Y,m,u⟩ := dale_keys_exists z w d x
  obtain ⟨a,b⟩ := u.exact x
  rw [a,b]
  exact u

end
end FastLDMI.Audit.Sites
