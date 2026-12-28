import GMP.Panels.AncestryPack

/-!
# Interval charts for the positive shell forest

The time stamps lie below 6N. Each raw position has a rank, its
immediate positive shell, and its outermost one. Missing owners are
zero. An integer test of one interval decides arbitrary ancestry.
-/

namespace GMP.Panels.Ancestry

open GMP.Cost

variable {d : Input} {c : Charts} {x y i j : ℕ} {ok : Fits d}

/-- The tile table is a proof witness only. -/
def Prepared (ok : Fits d) (c : Charts) : Prop :=
  ∃ a, Completed ok.tree a ∧ Layout d a c

theorem setup_spec (ok : Fits d) :
    let z := setup d
    z.1.1 = d ∧ Prepared ok z.1.2 ∧ z.2 ≤ 24+276*d.1 := by
  obtain ⟨hdr,chains,buildPay⟩ := build_result ok
  obtain ⟨stable,tiles,tourPay⟩ := chains.tour ok
  let t := tour ((d,ok.tree.size),(build d).1.2)
  obtain ⟨same,generated,packPay⟩ := pack_spec d t.1.2.2
  have e : (build d).1 = ((d,ok.tree.size),(build d).1.2) := Prod.ext hdr rfl
  simp only [setup,Cost.bind]
  rw [e,stable]
  refine ⟨same,⟨_,tiles,generated⟩,?_⟩
  unfold t at packPay
  have size : ok.tree.size = 3*d.1 := rfl
  dsimp only
  omega

def routine (K : Type) [Field K] [DecidableEq K] : Routine K Input (Input × Charts) :=
  ⟨setup,setup_checked⟩

theorem Fits.raw_valid (ok : Fits d) (bound : x < d.1) :
    2*d.1+x < ok.tree.size := by change _ < 3*d.1; omega

theorem Fits.cut_valid (ok : Fits d) (bound : x < 2*d.1) :
    x < ok.tree.size := by change _ < 3*d.1; omega

theorem Fits.raw_edge (ok : Fits d) (bound : x < d.1) :
    ok.tree.Child (row d x).smallest (2*d.1+x) := by
  refine ⟨by have := ok.pos; omega,ok.raw_valid bound,?_⟩
  change parent d _ = _
  simp [parent]

theorem Fits.cut_edge (ok : Fits d) (pos : 0 < x) (bound : x < 2*d.1) :
    ok.tree.Child (row d x).parent x := by
  exact ⟨pos,ok.cut_valid bound,ite_eq_left bound⟩

theorem Tree.start_inj {F : Tree} (u : x < F.size) (v : y < F.size)
    (eq : F.start x = F.start y) : x = y := by
  have a := at_time (t := (true,x)) (F := F) u eq
  have b := at_time (t := (true,y)) (F := F) v (rfl : F.start y = F.start y)
  exact congrArg Prod.snd (Option.some.inj (a.symm.trans b))

namespace Prepared

variable (h : Prepared ok c)
include h

theorem size : c.1.size = 2*d.1 ∧ c.2.size = d.1 := by
  obtain ⟨_,_,a⟩ := h
  exact ⟨a.cuts,a.raws⟩

theorem cut_info (hi : i < 2*d.1) :
    (cut c i).base = (row d i).base ∧ (cut c i).parent = (row d i).parent ∧
    ok.tree.Owns i (cut c i).owner ∧
    (cut c i).start = ok.tree.start i ∧ (cut c i).stop = ok.tree.stop i := by
  obtain ⟨a,done,l⟩ := h
  rw [l.nodes i hi]
  have v := ok.cut_valid hi
  exact ⟨rfl,rfl,done.owner i v,done.start i v,done.stop i v⟩

theorem owner (hi : 0 < i) (bound : i < 2*d.1) :
    ok.tree.Child 0 (cut c i).owner ∧ ok.tree.Below (cut c i).owner i :=
  (h.cut_info bound).2.2.1.resolve_left (fun e => hi.ne' e.1)

theorem raw_info (hx : x < d.1) :
    (raw c x).smallest = (row d x).smallest ∧
    (raw c x).owner = (if (row d x).smallest = 0 then 0 else (cut c (row d x).smallest).owner) ∧
    (raw c x).rank = ok.tree.start (2*d.1+x) := by
  have owner := (h.cut_info (ok.rawParent x hx)).2.2.1
  obtain ⟨a,done,l⟩ := h
  rw [l.points x hx]
  refine ⟨rfl,?_,done.start _ (ok.raw_valid hx)⟩
  by_cases e : (row d x).smallest = 0
  · simp [rawAt,e]
  · have u := owner.step (ok.raw_edge hx)
    rw [ite_eq_right e] at u
    simp only [rawAt,RawAt.owner,e,ite_false]
    exact (done.owner _ (ok.raw_valid hx)).unique u

theorem contains (hi : i < 2*d.1) (hx : x < d.1) :
    (cut c i).start ≤ (raw c x).rank ∧ (raw c x).rank < (cut c i).stop ↔
      ok.tree.Below i (2*d.1+x) := by
  obtain ⟨_,_,_,l,r⟩ := h.cut_info hi
  rw [l,r,(h.raw_info hx).2.2]
  exact ok.tree.contains (ok.cut_valid hi)

theorem nested (hi : i < 2*d.1) (hj : j < 2*d.1) :
    (cut c i).start ≤ (cut c j).start ∧ (cut c j).start < (cut c i).stop ↔
      ok.tree.Below i j := by
  obtain ⟨_,_,_,l,r⟩ := h.cut_info hi
  rw [l,r,(h.cut_info hj).2.2.2.1]
  exact ok.tree.contains (ok.cut_valid hi)

theorem start_inj (hi : i < 2*d.1) (hj : j < 2*d.1)
    (same : (cut c i).start = (cut c j).start) : i = j := by
  rw [(h.cut_info hi).2.2.2.1,(h.cut_info hj).2.2.2.1] at same
  exact Tree.start_inj (ok.cut_valid hi) (ok.cut_valid hj) same

theorem rank_inj (hx : x < d.1) (hy : y < d.1)
    (same : (raw c x).rank = (raw c y).rank) : x = y := by
  rw [(h.raw_info hx).2.2,(h.raw_info hy).2.2] at same
  exact Nat.add_left_cancel (Tree.start_inj (ok.raw_valid hx) (ok.raw_valid hy) same)

theorem bounds (hi : i < 2*d.1) :
    (cut c i).start < (cut c i).stop ∧ (cut c i).stop < 6*d.1 := by
  obtain ⟨_,_,_,l,r⟩ := h.cut_info hi
  rw [l,r]
  have sz : 2*ok.tree.size = 6*d.1 := by change 2*(3*d.1) = _; omega
  rw [← sz]
  exact ok.tree.bounds (ok.cut_valid hi)

theorem rank_lt (hx : x < d.1) : (raw c x).rank < 6*d.1 := by
  obtain ⟨l,r⟩ := ok.tree.bounds (ok.raw_valid hx)
  rw [(h.raw_info hx).2.2]
  exact l.trans (r.trans_eq (by change 2*(3*d.1) = _; omega))

end Prepared
end GMP.Panels.Ancestry
