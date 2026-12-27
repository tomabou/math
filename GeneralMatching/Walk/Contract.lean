import GeneralMatching.Walk.Close

/-! 一閉路の縮約と予約の復旧に必要な局所編集を同じ結果にまとめる。 -/
namespace GM.Walk
open Finset WM Search Owner Alarm Visit
noncomputable section

def enclose (n : ℕ) (X : State) (z k : ℕ) (c : Ports) : Change :=
  let B := X.1.2
  let tags := Owner.extend n B.1.2 z c
  let t := switch true n tags z B.1.1 c
  let h := closeTable n X.1.1 B.2.1 z k c
  let r := addRing n B.2.2 z c
  let b := Priority.adjust true n tags z X.2.1.2.1 c
  ((((t,tags),h,r),b,prepend X.2.2 z c),z::verts c,B.2.2,chooseRoots false n B.2.1 (verts c))

def vacant (X : State) := X.2.2.2.head?.getD 0
def close (n : ℕ) (X : State) (j e : ℕ) (a : Result) :=
  enclose n X (vacant X) a.1.1 (Search.around a.1.2 a.2.2 j e)

variable {F H : Tree} {G : Network} {K L : Cycles} {s s' : Paint} {τ δ : ℝ}
  {y a g y' a' g' : ℕ → ℝ} {i j k z v u w n e d m : ℕ} {S T U : Nodes}
  {l : List ℕ}
variable {E : Context} {X : State} {M N : World} {D : Change} {B : Site} {book : Log}

variable {c : Ports} {p q : Road} {a0 : Result}

theorem Good.enclose (h : Good E G d X M) (u : Resources E G)
    (a : Pivot (board M.F G M.y) M.s i j k k p q)
    (o : Crown M.F G M.y (circle k p q) z c) (first : X.2.2.2 = z::l) :
    ∃ N, Shifted E G d X M (Walk.enclose E.1.1 X z k c) N (newly M.F M.s (circle k p q)) := by
  have hz : z ∈ X.2.2.2 := first.symm ▸ List.mem_cons_self
  have room := (h.history.number hz).1.trans_le u.room
  have hi := mem_light.mp a.left.endAt
  have w := close_table h.ready.card h.ready.sm o room hi.1 hi.2
  have shrink := w.shrinks o
  have log := h.history.join u.room o first shrink.sub
  have sm := (Peel.Short.range u.room).sub log.space
  have old := h.ready.sm.sub M.F.leaves_sub
  obtain ⟨r',expand,tag⟩ := extend_ok o (Index.toHeavy h.ready.stamp) h.ready.tag h.ready.sm room
  have t := h.ready.stamp.join o h.scene.toSound expand tag old
  let B := closeTable E.1.1 X.1.1 X.1.2.2.1 z k c
  let N : World := ⟨o.fold.grow,makeCycle M.K z c,updated o.fold.grow M.s E.1.1 B,
    slice M.F.I M.y,intercept E.1.1 B,r'⟩
  have sc := o.saved h.scene a rfl (w.active_z o) (fun _ hv no => (w.same_root o hv no).1)
  have eq : (verts c).toFinset = circle k p q := o.ring.covers
  refine ⟨N,⟨sc,⟨sm,t,tag,w.aligned o⟩,log⟩,w.bridge o,fun _ f => f.join h.ready.stamp o h.scene.toSound
    expand tag old,close_fit o h.ready.sm room,?_,?_,?_⟩
  · intro v _ no
    change v ∉ z::verts c at no
    rw [List.mem_cons,not_or] at no
    exact w.keeps o no.1 (by rw [←eq,List.mem_toFinset];exact no.2)
  · have sub := (filter_subset _ _ : cold M.s (circle k p q) ⊆ _).trans o.sub
    have cat : Catalog (circle k p q) id (verts c) := eq ▸ Catalog.ids o.ring.once
    exact ⟨M.F,M.K,_,h.scene.toDesign,h.history.table,sub,choose_cold h.ready.card o.sub cat,
      M.F.root_tips.of_subset sub⟩
  · change Pays _ _ _ _ _ (z::verts c).length
    rw [List.length_cons,verts_length,←o.ring.card]
    exact shrink.merge (w.spread o) (root_merge o) (by rw [o.ring.card]; exact o.ring.size)

theorem Good.close (h : Good E G d X M) (u : Resources E G)
    (edge : Arc (board M.F G M.y) i e j) (a : Hit (board M.F G M.y) M.s i j a0)
    (eq : a0.1.1 = a0.2.1) :
    let D := Walk.close E.1.1 X j e a0
    ∃ N S, Shifted E G d X M D N S ∧ len a0 + 1 ≤ price D G S := by
  obtain ⟨⟨k,p⟩,k',q⟩ := a0
  change k = k' at eq; subst k'
  change Pivot _ _ _ _ k k p q at a
  obtain ⟨z,l,first⟩ := h.history.head h.scene.odd (h.toFoundation.leaves u) ⟨i,edge.left⟩
  have hz := h.history.number (i:=z) (by rw [first]; exact List.mem_cons_self)
  have o : Crown M.F G M.y (circle k p q) z (Search.around p q j e) :=
    ⟨a.loop h.scene.legal.toForest edge.symm,a.loop_sub,hz.2⟩
  obtain ⟨N,next⟩ := h.enclose u a o first
  simp only [Walk.close,vacant,first,List.head?_cons,Option.getD_some]
  refine ⟨N,_,next,?_⟩
  simp only [price,Walk.enclose,len,List.length_cons,verts_length,around_length]
  omega

end
end GM.Walk
