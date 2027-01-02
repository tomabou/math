import NR15.Tier.UaPaint
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Small.Screen.Glaze
open NR15.Chamber
open NR53 Front Phys Wedge Wedge.Spin Matrix Finset Classical
open NR53.Phys.Reader NR53.Phys.Reader.Collect
open NR53.Repair NR53.Repair.Actual
variable {F : Type} [Field F] {n a : ℕ} [DecidableEq F]
  {i j : Fin n} {k q : ℕ} {u v : Pile F} {z y : Cabinet F}
  {h : Fin n → Pile F} {p π s : Fin n → ℤ} {P : FamilyOut F (Fin n)}
  {d : Plate F n} {L : Set (Fin n)}
set_option maxHeartbeats 850000


def coat (d : Plate F n) : Plate F n := { d with old := fun i => keep (d.old i) }

theorem points (b : d.Points h L) :
    (coat d).Points (fun i => keep (h i)) L := by
  refine ⟨b.exists_at,fun i e => prev (b.from_old i e) (b.exists_at i e),?_,?_,?_⟩
  · intro i e
    rw [kept_top _ (b.exists_at i e)]
    exact b.head i e
  · intro i e
    rw [kept_top _ (b.exists_at i e)]
    exact b.coeff i e
  intro i e k m
  rw [kept_top _ (b.exists_at i e)]
  exact b.entry i e k m

theorem inside (b : d.Inside s j L P) : (coat d).Inside s j L P :=
  ⟨b.child,b.subset,b.pinned,b.price,b.distinct,b.legal,b.raw⟩

theorem shelf (b : Shelf s p h j L P) :
    Shelf s p (fun i => keep (h i)) j L P := by
  induction b with
  | flat m v e z => exact .flat m v e z
  | @high p h j L P d x m v g e u q t _ a r ih =>
    exact .high (d:=coat d) m v g e u (points q) (inside t) ih a r

theorem past (b : Past h π p j L) :
    Past (fun i => keep (h i)) π p j L := by
  intro i e
  exact ⟨trueDepth (b i e).1,(b i e).2.trans (old _ _ _ _).symm⟩

theorem rapid (b : Rapid.Good n (Roll.layer z)) :
    Rapid.Good n (Roll.layer (smooth z)) := by
  obtain ⟨a,p,h,S,T,s,π,c,d,u⟩ := b.shelves
  refine ⟨fun i => sums (b.sums i),a,p,fun i => keep (h i),S,T,s,π,
    ⟨c.size,c.head,c.price,fun i e => same (c.old i e),c.off⟩,?_,?_⟩
  · exact fun j m => shelf (d j m)
  exact fun j m => past (u j m)

end NR15.Small.Screen.Glaze
