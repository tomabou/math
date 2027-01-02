import NR53.PairTry

/-! Rejection and acceptance update the same cache invariant.
Every success gives an actual length-one augmentation. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary.Greedy
open Finset Matrix Module
variable {F : Type} [Field F] {r p : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r} {e : LocalAxes J S ≃ Fin r}
variable {E : Coefs F r} {i : Fin p} {l k : Fin r}
variable [DecidableEq F] {x : Input F} {u v : Answer}
variable {z z' : Local F} {P H : ℕ}

omit [DecidableEq F] in
theorem TrueAt.valid (a : TrueAt x z) : Valid (x,z.1) := by
  obtain ⟨_,w,_⟩ := a
  exact w.completed

def bump (z z' : Local F) : ℕ := if subtotal z.2 < subtotal z'.2 then 1 else 0

structure Single (x : Input F) (z z' : Local F) (i : Fin x.pairs) : Prop where
  valid : TrueAt x z'
  diff : subtotal z'.2 = subtotal z.2 + 2*bump z z'
  blocked : Blocked x.matrix (pairsAt x z'.1) i
  update : z' = z ∨
    (bump z z' = 1 ∧ pairsAt x z'.1 = insert i (pairsAt x z.1) ∧
      Augment x.matrix (pairsAt x z.1) (unitsAt x z.1) (pairsAt x z'.1) (unitsAt x z'.1))

theorem single (a : TrueAt x z) (i : Fin x.pairs) :
    Single x z (test x.rows z i.val) i := by
  obtain ⟨E,h,b⟩ := a
  let d := trial x.rows z.1.2 z.2 i.val
  rcases outcome h b (mask x z.1) i with ⟨t,f⟩|⟨t,l,k,y,w,p,j⟩
  · have u : test x.rows z i.val = z := by rw [test,accept,ite_eq_right (by rw [t];decide)]
    rw [u]
    exact ⟨⟨_,h,b⟩,by simp [bump],f,.inl rfl⟩
  · let L := test x.rows z i.val
    have e : L.1 = mark z.1 i.val l.val k.val ∧
        L.2 = push (push z.2 d.2.1) d.2.2 := by
      change d.1 = true at t
      change d.2.1.1 = l.val at y
      change d.2.2.1 = k.val at w
      unfold L test accept
      generalize hd : trial x.rows z.1.2 z.2 i.val = D
      change d = D at hd
      subst D
      rw [ite_eq_left t]
      exact ⟨congrArg₂ (mark z.1 i.val) y w,rfl⟩
    have q : pairsAt x L.1 = insert i (pairsAt x z.1) := by rw [e.1,mark_pair]
    have s : unitsAt x L.1 = ((unitsAt x z.1).erase l).erase k := by rw [e.1,mark_unit]
    have u : bump z L = 1 := by rw [bump,e.2,push_count,push_count,ite_eq_left (by omega)]
    change Single x z L i
    constructor
    · unfold TrueAt
      rw [e.2,s,q];exact ⟨_,p.live h,j⟩
    · rw [u,e.2,push_count,push_count]
    · exact Or.inl (by rw [q];exact mem_insert_self _ _)
    · right
      refine ⟨u,q,?_⟩
      rw [q,s]
      have sub : ((unitsAt x z.1).erase l).erase k ⊆ unitsAt x z.1 :=
        (erase_subset _ _).trans (erase_subset _ _)
      refine ⟨(p.live h).completed,sub,?_⟩
      have := card_sdiff_add_card_eq_card sub
      have := p.count;omega

omit [DecidableEq F] in
theorem Single.facts {i : Fin x.pairs} (e : Single x z z' i) (a : TrueAt x z) :
    pairsAt x z.1 ⊆ pairsAt x z'.1 ∧ unitsAt x z'.1 ⊆ unitsAt x z.1 ∧
    (pairsAt x z'.1).card = (pairsAt x z.1).card + bump z z' := by
  rcases e.update with rfl|⟨t,q,k⟩
  · exact ⟨subset_rfl,subset_rfl,by simp [bump]⟩
  refine ⟨by rw [q];exact subset_insert _ _,k.2.1,?_⟩
  rw [t]
  exact k.gain a.valid

end NR53.Ordinary.Greedy
