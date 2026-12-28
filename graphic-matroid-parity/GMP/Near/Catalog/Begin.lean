import GMP.Near.Catalog.Prepare

/-!
# Installing one numerical state

Both structures use the same cut array in this execution. The
price includes the actual calls for gathering its entries.
-/

namespace GMP.Near.Catalog

open GMP.Cost GMP.Near.Bins GMP.Near.Aggregate GMP.Near.Short

variable {k : ℕ} {E D T H Q : Type} {p : Method k} {s : Source k} {N : Network}
    {z : Depot} {b : Ledger E T H} {rates : Rates} {S : Snapshot E} {U : Menu}
    {v : Resident p E T} {l : Local E D T H Q} {a : Access E} {g : Gate E}
    {r : Picker E} {c : Cuts} {A B W P : ℕ}

def GatherBound (r : Picker E) (A : ℕ) :=
  ∀ S m z K C e, Stock z → Observes r S m (file z) K C → S.valid e →
    let y := lines r ((z,K),e)
    Supplied z m K y.1 ∧ y.2 ≤ A+owners (file z)*K*(A+C)

theorem gather_bound (r : Picker E) : ∃ A, GatherBound r A := lines_spec r

def StartLaw (l : Local E D T H Q) (b : Ledger E T H) (z : Depot)
    (S : Snapshot E) (U : Menu) (c : Cuts) (W : ℕ) :=
  ∀ e t c', S.valid e → b.stored c S t → Ordered U z c' → Refines c c' →
    let y := l.install (((e,c'),U.copies),t)
    b.valid U c' S y.1 ∧ y.2+b.credit y.1 ≤ b.money t+W

def statePrice (rates : Rates) (z : Depot) (U : Menu) (c : Cuts) (A B W P : ℕ) :=
  A+owners (file z)*U.width*(A+B)+W+rates.state*effort (z,c) U.copies P+2

theorem activate_spec
    (lists : Bins.Bounds a g rates) (gather : GatherBound r A)
    (labels : Labels (file z) N.g) (ready : Staged p s N z b S c v)
    (reads : Observes r S U.cuts (file z) U.width B)
    (tests : U.Tests (file z) S g P) (coherent : U.Coherent z)
    (progress : ∀ c', Supplied z U.cuts U.width c' → Refines c c')
    (run : StartLaw l b z S U c W) :
    let w := activate p l r g ((U.width,U.copies),v)
    ∃ c', Running p s N z b rates S U c' w.1 ∧ (get w.1).2 = (out v).2 ∧
      w.2+balance b rates S w.1 ≤ reserve b rates S v+statePrice rates z U c' A B W P := by
  have eq := ready.home
  subst z
  obtain ⟨entries,time⟩ := gather S U.cuts _ _ B _ ready.ready.stock reads ready.ready.valid
  have ordered : Ordered U _ _ := ⟨entries,coherent⟩
  obtain ⟨valid,credit⟩ := run _ _ _ ready.ready.valid ready.stored ordered (progress _ entries)
  have fresh := ready.ready.later (Changes.refl S) (progress _ entries) _ ready.ready.valid
  obtain ⟨online,paid,work⟩ := lists.rebuild _ _ _ _ v.2.2.1 ordered.rule _ fresh
    entries.correct (ordered.testing tests) labels
  simp only [activate,start,supply,Cost.bind,Reduction.ArrayCode.keep,ready.graph]
  refine ⟨_,⟨ready.base,ordered,online,valid⟩,paid,?_⟩
  simp only [balance,reserve,statePrice,Ordered.rule] at work ⊢
  omega

end GMP.Near.Catalog
