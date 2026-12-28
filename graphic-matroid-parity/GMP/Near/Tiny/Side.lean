import GMP.Near.Tiny.Request

/-!
# Instantiating the direct-list branch of the aggregate search
-/

namespace GMP.Near.Tiny

open GMP.Cost GMP.Queries.Digit GMP.Reduction.ArrayCode

variable {E : Type}

def side (S : Bins.Snapshot E) (v : Shelf) (cols : Short.Columns) (C F : ℕ) :
    Aggregate.Side Short.Columns Register where
  data := cols
  valid x := x.1 = v ∧ Valid v.1.1.1 v.2.1.1.2 S x.2
  bank x := bank v.1.1.1 v.2.1.1.2 C x.2
  fee := F
  peak := 0

variable {k C F : ℕ} {rev : Bool} {b : Bins.Access E} {e : E} {S : Bins.Snapshot E}
    {v : Shelf} {c : Aggregate.Choice} {y : Bins.Feed} {z : Bins.Depot} {d : Bins.Cuts}
    {U : Short.Menu}

private theorem certify (h : Certified k y z d U v)
    (f : Start E → Run (Words × ℕ)) (checked : Checked Bit (fun z => keep z.1 (f z)))
    (respond : ∀ S v P w, Legal k rev b S v P →
      owner v < (place v).lib.1.size → Valid (place v).d (place v).lib S w →
      let r := f (v,w)
      Valid (place v).d (place v).lib S r.1.1 ∧
      Union.Result ((place v).wanted P S (ref v)) r.1.2 ∧
      r.2+bank (place v).d (place v).lib C r.1.1 ≤ bank (place v).d (place v).lib C w+F)
    (names : Bins.Honors (z,d) S b) (valid : S.valid e)
    (a : ∀ t, Aggregate.copy c t < U.copies) (le : c.2 ≤ S.references)
    (cols : Short.Columns) :
    Aggregate.DirectLaw (side S v cols C F) ⟨packed f,checkedPacked checked⟩ e c y.1.1
      (Aggregate.eligible S c.2 (numeric y U c rev cols)) := by
  intro r hr sm state init
  rcases state with ⟨u,w⟩
  change u = v ∧ _ at init
  obtain ⟨eq,ok⟩ := init
  subst v
  simp only [side,packed]
  let x : Incoming E := ((((c,cols),e),r),u)
  have chart := h.planned.index.choose_spec.chart
  have lt := (chart.owner_lt hr).trans_eq chart.size.symm
  let P := numeric y U c rev cols
  have legal : Legal k rev b S x P :=
    ⟨h.table,h.tests (v := x) rev lt a,(h.planned.known lt).reads names valid le⟩
  obtain ⟨updated,answer,time⟩ := respond S x P w legal lt ok
  have exactScope :
      (place x).wanted P S (ref x) =
        Aggregate.scope y.1.1 (Aggregate.eligible S c.2 P) r.1 := by
    funext i
    apply propext
    exact and_congr (chart.contains (i := i) hr sm).symm Iff.rfl
  rw [exactScope] at answer
  exact ⟨⟨trivial,updated⟩,answer,time.trans (Nat.le_add_right _ _)⟩

theorem Certified.law (h : Certified k y z d U v) (respond : Responds k rev b C F)
    (names : Bins.Honors (z,d) S b) (valid : S.valid e)
    (a : ∀ t, Aggregate.copy c t < U.copies) (le : c.2 ≤ S.references)
    (cols : Short.Columns) :
    Aggregate.DirectLaw (side S v cols C F) (direct k rev b) e c y.1.1
      (Aggregate.eligible S c.2 (numeric y U c rev cols)) :=
  certify h (runOne k rev b) (checkedRunOne k rev b) respond names valid a le cols

theorem stable {T : Bins.Snapshot E} (change : Bins.Changes S T)
    {w : Register} {cols : Short.Columns} (ok : (side S v cols C F).valid w) (fresh : Short.Columns) :
    (side T v fresh C F).valid w := ⟨ok.1,ok.2.later change⟩

end GMP.Near.Tiny
