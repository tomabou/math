import Rank2.Internal.NajiPath

/-! Bouchet's prime vertex-deletion lemma, by elementary split arguments. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Internal.Naji
open Set
variable {V : Type} {E : V → V → Prop} {v a b : V}

theorem Two.extend (d : Two E v a b) (p : Prime E) {x y : V} (s : PairCut E v x y) :
    ∃ F : V → V → Prop, Via E F ∧ ∃ a v w b, ShortPath F a v w b := by
  have aux (x y r : V) (d : Two E v x r)
      (g : Two E x v y ∨ Same E v x y) :
      ∃ F : V → V → Prop, Via E F ∧ ∃ a v w b, ShortPath F a v w b := by
    rcases g with h|h
    · exact ⟨E,.refl,r,v,x,y,d.rev,h⟩
    · obtain ⟨F,hF,h',q⟩ := h.reduce p r
      exact ⟨F,hF,r,v,x,y,(q d).2.rev,h'⟩
  have aux' (x y : V) (g : Two E x v y ∨ Same E v x y) :
      ∃ F : V → V → Prop, Via E F ∧ ∃ a v w b, ShortPath F a v w b := by
    have et : E v x := g.elim (fun e => p.symm e.left) (fun e => e.touch)
    rcases d.only _ et with rfl|rfl
    · exact aux _ _ _ d g
    · exact aux _ _ _ d.rev g
  rcases s.classify p with e|e|e|e
  · exact aux' _ _ (.inl e)
  · exact aux' _ _ (.inl e)
  · exact aux' _ _ (.inr e)
  · exact aux' _ _ (.inr e)

/-- A locally equivalent graph has a deletion that stays prime. -/
theorem Prime.deletion (p : Prime E) (hn : 6 ≤ Nat.card V) :
    ∃ F : V → V → Prop, Via E F ∧ ∃ v, Prime (drop F v) := by
  by_contra! h
  have aux (F : V → V → Prop) (q : Via E F) (v : V) :
      (∃ a b, PairCut F v a b) ∨ (∃ a b, PairCut (Naji.flip F v) v a b) := by
    have g := q.prime p
    obtain ⟨S,T,s⟩ := Split.lift g hn v (h F q v)
    obtain ⟨R,U,r⟩ := Split.lift (g.flip v) hn v (h _ (q.step v) v)
    exact s.two g r
  have h2 : ∃ F : V → V → Prop, Via E F ∧ ∃ v a b, Two F v a b := by
    have := p.finite
    obtain ⟨v,-⟩ := (Set.ncard_pos (s := (univ : Set V))).mp (by rw [ncard_univ]; omega)
    rcases aux E .refl v with ⟨a,b,s⟩|⟨a,b,s⟩
    · exact s.degree2 p
    · obtain ⟨F,hF,t⟩ := s.degree2 (p.flip v)
      exact ⟨F,(Via.refl.step v).trans hF,t⟩
  obtain ⟨F,q,v,a,b,d⟩ := h2
  have g := q.prime p
  have path : ∃ G : V → V → Prop, Via E G ∧ ∃ a v w b, ShortPath G a v w b := by
    rcases aux F q v with ⟨x,y,s⟩|⟨x,y,s⟩
    · obtain ⟨G,q',t⟩ := d.extend g s
      exact ⟨G,q.trans q',t⟩
    · obtain ⟨G,q',t⟩ := (d.at_pivot g).extend (g.flip v) s
      exact ⟨G,(q.step v).trans q',t⟩
  obtain ⟨G,r,x,i,j,y,f⟩ := path
  have hG := r.prime p
  obtain ⟨t,ti,tj,ht⟩ := f.fails hG hn (h _ (r.step i) i)
  rcases aux G r t with ⟨a,b,s⟩|⟨a,b,s⟩
  · exact f.forbid hG hn ti tj ht s
  · have tk := ht.excl (hG.ne f.L.left) f.R.diff
    have tl := ht.excl f.L.diff.symm (hG.ne f.R.right)
    have f' := ShortPath.mk (f.L.change tk) (f.R.change tl)
    exact f'.forbid (hG.flip t) hn ti tj (ht.at_pivot hG) s

end Rank2.Internal.Naji
