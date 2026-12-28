import GMP.Common.Basis
import GMP.Common.Inverse
import GMP.Common.Single

/-!
# On every execution the proposed substitution is valid
-/

namespace GMP.Panels.FrozenChart

open GMP.Graphic GMP.Search GMP.Search.Ordered.Input UMP.HI
open UMP.HI.Config UMP.HI.Reverse UMP.Frozen UMP.Cover Finset

variable {n m k i : ℕ} {G : Instance (Fin n) (Fin m)} {s : UMP.Selection m}
  {t : State (Node n m) Bit} {a : Frozen.Archive}
  (h : FrozenChart G s t k a) {x : Node n m}
  {Q : UMP.Selection m} {D : Finset (Fin n)}
  {j u f : ℕ} {y z : Node n m}
  {M : Finset (Node n m × Node n m)} {e : Node n m × Node n m}

open Sum
open scoped Classical Matrix
open GMP.Trail GMP.Search.Names

variable {v w p q : Node n m} {L : Library}
  {l u₁ u₂ : List (Node n m × Node n m)} {r : ℕ → Node n m}

theorem bundle_self (ok : Valid h L) (hi : h.family.keep k i)
    (here : h.exposedHere i x) (sc : t.Listed x) : h.bundle i x x = 1 := by
  have nz := h.label_nonzero ok.lineage sc
  have some : (h.code x).1 ≠ none := by
    intro no
    have no' : (h.code x).2 = none := by
      cases e : (h.code x).2 with
      | none => rfl
      | some y => exact (((h.codeForest ok.lineage).paired e).2 no).elim
    exact nz (by funext z; simp [glyph,no,no'])
  obtain ⟨v,fst⟩ := Option.ne_none_iff_exists'.mp some
  obtain ⟨l,walk⟩ := ok.real (h.direct_origin hi here fst)
  obtain ⟨y,ys,rfl,key⟩ := walk.cons
  obtain rfl := (h.codeForest ok.lineage).unique fst key
  rw [h.bundle_eq fst,limitTo,ite_eq_left here.1,ok.path walk]
  exact ite_eq_left List.mem_cons_self

theorem proposed_ok (ok : Valid h L) : h.ChangeOfBasis h.proposed := by
  constructor
  · intro x
    rw [proposed]
    split
    · next e =>
      obtain ⟨sx,_,hi,mx⟩ := e.choose_spec
      exact h.bundle_self ok hi mx sx
    exact ite_eq_left rfl
  · intro x y nz
    rw [proposed] at nz
    split at nz
    · next e =>
      obtain ⟨sx,_,hi,mx⟩ := e.choose_spec
      obtain ⟨my,lv,sy⟩ := h.slab ok hi mx y nz
      exact h.same_region hi mx my lv sx sy
    obtain rfl : x = y := by simpa [atom] using nz
    exact h.together_self x
  · intro x
    by_cases e : ∃ i, h.Switch x i
    · obtain ⟨i,hx⟩ := e
      obtain ⟨sx,high,hi,mx⟩ := hx
      have eq := h.proposed_eq (show h.Switch x i from ⟨sx,high,hi,mx⟩)
      rcases h.invert ok hi mx sx with same|⟨y,my,lv,sy,split⟩
      · exact .inl (same.trans eq.symm)
      have hy : h.Switch y i := ⟨sy,lv.symm ▸ high,hi,my⟩
      exact .inr ⟨y,h.same_region hi mx my lv sx sy,by rw [eq,h.proposed_eq hy,split]⟩
    exact .inl (by rw [proposed,dite_eq_right e])

theorem switched (ok : Valid h L) (e : h.Switch x i) : h.unitBasis x = h.bundle i x := by
  rw [unitBasis,ite_eq_left (h.proposed_ok ok),h.proposed_eq e]

end GMP.Panels.FrozenChart
