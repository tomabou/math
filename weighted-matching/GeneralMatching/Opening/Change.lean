import GeneralMatching.Opening.Bridge

/-! 展開した直後の所属表とラベルから、予約を更新する根と新たに走査する根を得る。 -/
namespace GM.Opening
open Finset WM Search Owner Alarm Visit Walk
noncomputable section

abbrev Draft := ℕ × ℕ × Patch

def detach (n : ℕ) (X : State) (z : ℕ) (p : Ports) :=
  switch false n X.1.2.1.2 z X.1.2.1.1 p

def assemble (n : ℕ) (X : State) (z : ℕ) (p : Ports) (t : Atlas) (i : ℕ) (h : Cards) : Walk.Change :=
  let c := X.1.2.2.2
  let q := X.1.2.1.2
  let B : Site := ((t,q),h,eraseRing n c z)
  let b := Priority.adjust false n q z X.2.1.2.1 p
  ((B,b,X.2.2),z::i::verts p,c,chooseRoots true n h (verts p))

def repaint (n : ℕ) (X : State) (z : ℕ) (p : Ports) (t : Atlas) (w : Draft) : Walk.Change :=
  assemble n X z p t w.1 (table n X.1.1 X.1.2.2.1 z w.1 w.2.1 w.2.2)

variable {F : Tree} {G : Network} {K : Cycles} {s : Paint} {y g : ℕ → ℝ}
  {n i j k z e f a b d v : ℕ} {τ : ℝ} {h h' : Cards} {l : Patch}
  {E : Context} {X : State} {M : World} {p : Ports}

def revised (M : World) (o : Unfold M.F M.y z) (n : ℕ) (h : Cards) : World :=
  { M with F := o.tree, s := Walk.updated o.tree M.s n h, g := intercept n h }

theorem assemble_ok (u : Resources E G) (h : Good E G d X M) (o : Unfold M.F M.y z)
    (r : Repainted E.1.1 M.F M.s M.y X.1.1 M.g X.1.2.2.1 h' z i b l)
    (sc : Scene o.tree G M.K M.y (Walk.updated o.tree M.s E.1.1 h') d) :
    Shifted E G d X M
      (assemble E.1.1 X z (M.K z) (detach E.1.1 X z (M.K z)) i h')
      (revised M o E.1.1 h') (exposed o (Walk.updated o.tree M.s E.1.1 h')) := by
  have old := h.scene.toDesign
  have cat := old.child_order (M.F.roots o.root)
  have sub : M.F.C z ⊆ o.tree.R := fun _ hc => o.inside hc
  have sm := h.ready.sm.sub M.F.leaves_sub
  have stamp := h.ready.stamp.cut o old h.ready.tag sm
  have arch := h.history.cut u.room o r.inner (r.shrinks o).sub
  refine ⟨⟨sc,⟨h.ready.sm.sub o.keep.small,stamp,h.ready.tag.cut o,r.aligned o⟩,arch⟩,
    r.bridge o,fun _ sync => sync.cut h.ready.stamp o old h.ready.tag sm,
    fits h.ready.sm o.root r.old cat,?_,?_,?_⟩
  · intro j _ hj
    change j ∉ z::i::verts (M.K z) at hj
    rw [List.mem_cons,List.mem_cons,not_or,not_or] at hj
    exact r.keeps o hj.1 hj.2.1 (fun hc => hj.2.2 (cat.get hc))
  · exact ⟨o.tree,M.K,_,sc.toDesign,RealizesAt.sub h.history.table o.keep.small,
      (filter_subset ..).trans sub,choose_lit (r.aligned o) sub cat,
      o.tree.root_tips.of_subset ((filter_subset ..).trans sub)⟩
  · change Pays _ _ _ _ _ (z::i::verts (M.K z)).length
    rw [List.length_cons,List.length_cons,cat.length]
    exact (r.shrinks o).openAt (r.spread o) o.root r.inner (notMem_erase z M.F.I) (root_open o)

theorem repaint_ok (u : Resources E G) (h : Good E G d X M) (o : Unfold M.F M.y z)
    (w : Hop (board M.F G M.y) M.s i z f e k)
    (ea : a = o.tree.top (G.a e) + o.tree.top (G.b e) - k)
    (eb : b = o.tree.top (G.a f) + o.tree.top (G.b f) - i) :
    ∃ N S, Shifted E G d X M
      (repaint E.1.1 X z (M.K z) (detach E.1.1 X z (M.K z))
        (i,b,Search.P.arrange e b f a (M.K z))) N S := by
  obtain ⟨ha,_⟩ := o.redirect h.scene.toDesign w.leave.symm ea
  obtain ⟨hb,_⟩ := o.redirect h.scene.toDesign w.enter eb
  have route := side_spec (o.route h.scene.toSound) ha hb
  have cat : Catalog (M.F.C z) id ((Search.P.arrange e b f a (M.K z)).map Prod.fst) :=
    (route.catalog e f).2 ▸ Catalog.ids (route.catalog e f).1
  have r := table_ok h.ready.card h.ready.sm o w.inner w.enter.left w.outer cat b
  have sc := o.saved h.scene w ea eb (r.previous o) (r.assigned o)
    (fun _ hr nz ni => (r.same_root o hr nz ni).1)
  exact ⟨_,_,assemble_ok u h o r sc⟩

end
end GM.Opening

