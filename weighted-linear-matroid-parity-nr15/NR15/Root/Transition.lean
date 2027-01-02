import NR15.Root.Quota

/-! Heavy-path decomposition with sparse bilateral adjacency. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.Root.DNS.Spine
open NR53 NR15.Run Finset RangeCheck Chain
variable {F I H : Type} [Field F] [DecidableEq F] [DecidableEq I] [Fintype I]
  {K : Matrix I I F} {L : I → H} {e : I → ℕ} {χ : I → Bool}
  {a n b : ℕ} {i j : I} {S T : Finset I}
  {U : Bool → Finset ℕ} {k : Bool → ℕ} {r : Bool → Index}
  {d : Many.Sides Bank} {x : Surface F} {δ : I → Finset I}
  {h : I → I} {o : Mem ℕ}


variable {l : Blocks} (v : Now K h e χ δ U k x o T d r)
include v
theorem Now.go (m : Made K h e χ T l) (a : T.Nonempty) :
    ∃ x' d' l' T' r' c, Chain.cap x' = Chain.cap x ∧ area x' = area x ∧
      Now K h e χ δ U k x' o T' d' r' ∧ Made K h e χ T' l' ∧ T'.card < T.card ∧
      Go (((x,o),d),l) (((x',o),d'),l') (Engine.time (Chain.cap x) c) ∧
      c*area x + Spine.quota K h χ e U k x' T' r' ≤ Spine.quota K h χ e U k x T r := by
  have : Nonempty T := a.to_subtype
  obtain ⟨z,f,b,D,b₁,dec,bk,w,p,n,t⟩ := allocate (d:=d) (r:=r)
    v.prepared v.frame (o:=o) (fun i => v.env.rank _) (fun c => (v.edit c).2)
  obtain ⟨q,u⟩ := p
  rw [image_cast] at q
  rw [image_cast,cast_compl] at u
  let S := castOut D
  have sl : Slice K h χ e T S (entry z) :=
    ⟨n.image _,sub_out D,cast_all w.all,q,taken w⟩
  have ed : Edit x U k z.1 f (T.image e) (chunks x) := fun c => ⟨(v.edit c).1,bk c⟩
  obtain ⟨tables,edit,pay⟩ := ed.down q (image_mono _ sl.side)
  rw [← image_sdiff _ _ v.env.inj] at edit
  have next := v.down sl.full z tables f edit u
  have card : (T \ S).card < T.card := by
    rw [card_sdiff_of_subset sl.side]
    have := card_pos.mpr sl.ne
    have := card_le_card sl.side
    omega
  rw [cast_cross] at t
  let c := b + (expense x U (S.image e)+1)
  refine ⟨renew x tables z.2.2.2,z.1,push l (entry z),T \ S,f,c,rfl,rfl,next,m.next sl,card,?_,v.quota sl t⟩
  exact ⟨by simp [active,v.len,card_pos.mpr a],Engine.time_pos _ (by unfold c; omega),
    _,_,dec,Engine.time_mono _ (Nat.le_add_right ..),
    _,_,pay,Engine.time_mono _ (Nat.le_add_left ..),rfl⟩

omit v in
theorem Now.total {T : Finset I} {x : Surface F} {l : Blocks} {d : Many.Sides Bank} {r : Bool → Index}
    (v : Now K h e χ δ U k x o T d r) (m : Made K h e χ T l) :
    ∃ z b j, Walk Go (((x,o),d),l) z (Engine.time (Chain.cap x) b) j ∧
      j ≤ T.card ∧ active z = false ∧ Made K h e χ ∅ z.2 ∧
      b*area x ≤ Spine.quota K h χ e U k x T r := by
  by_cases y : T.Nonempty
  · obtain ⟨x',d',l',T',r',c,s,e,g,m',p,a,q⟩ := v.go m y
    obtain ⟨z,b,j,w,t,u,k',b₁⟩ := Now.total g m'
    rw [s] at w
    rw [e] at b₁
    refine ⟨z,c+b,j+1,?_,by omega,u,k',?_⟩
    · rw [show Engine.time (Chain.cap x) (c+b) = Engine.time (Chain.cap x) c +
        Engine.time (Chain.cap x) b by simp [Engine.time,Nat.mul_add]]
      exact .cons a w
    rw [Nat.add_mul]
    omega
  rw [not_nonempty_iff_eq_empty] at y
  subst T
  refine ⟨(((x,o),d),l),0,0,?_,le_rfl,?_,m,by simp⟩
  · rw [show Engine.time (Chain.cap x) 0 = 0 by simp [Engine.time]]
    exact .nil _
  simp [active,v.len]
termination_by T.card

end NR15.Root.DNS.Spine

