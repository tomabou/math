import GMP.Small.State

/-! # Taking or skipping one edge, retaining the packed input -/

namespace GMP.Small

open GMP.Cost GMP.Reduction.ArrayCode GMP.Greedy Finset

abbrev Info := (ℕ × ℕ × ℕ) × Edge
abbrev Decision := (Info × Buffers) × Edge

def sizeOrder (z : Array ℕ × Edge) := choose z.1 z.2

def union (z : Edge × Cells) := Greedy.attach z.2 z.1.1 z.1.2

def locate (s : Info × Buffers) := keep s (side s.2.1.1 s.1.2)

def skip (q : Buffers) : Run Buffers :=
  Cost.bind (frame appendCell ((q.1,q.2.2),q.2.1,false)) fun u =>
  ret (u.1.1,u.2,u.1.2)

def take (q : Decision) : Run Buffers :=
  Cost.bind (sizeOrder (q.1.2.1.2,q.2)) fun u =>
  Cost.bind (frame fuse ((u,q.1.2.1.2,q.1.2.2.1),(q.1.1.1,q.1.1.2,u.1),
    q.1.2.1.1,q.1.2.2.2)) fun z =>
  Cost.bind (frame union ((z.1.2.2,z.2.2),z.1.1,z.2.1,z.1.2.1)) fun v =>
  Cost.bind (frame appendCell ((v.2,v.1.2),v.1.1,true)) fun a =>
  ret (a.1.1,a.2,a.1.2)

def decideEdge (q : Decision) : Run Buffers :=
  branch (Cost.eq q.2.1 q.2.2) (fun _ => skip q.1.2) (fun _ => take q)

def offer (s : Info × Buffers) := Cost.bind (locate s) decideEdge

theorem locate_checked : Checked Bit locate :=
  checkedSide (by certify_cost) (by certify_cost)

theorem skip_checked : Checked Bit skip := by
  certify_cost [Checked.appendCell (F := Bit) (.scalar .bit)]

theorem take_checked : Checked Bit take := by
  have h : Expr Bit sizeOrder := exprChoose
  have k : Checked Bit union := checkedAttach
  change Checked Bit take
  certify_cost [fuse_checked,Checked.appendCell (F := Bit) (.scalar .bit)]

theorem offer_checked : Checked Bit offer := by
  have d : Checked Bit decideEdge := by certify_cost [skip_checked,take_checked]
  exact .pipe locate_checked d

variable {n e : ℕ} {g : Graph n e} {q : Buffers} {c : Color n}
  {S : Finset (Fin e)} {i : Fin e}

def trial (g : Graph n e) (i : Fin e) : Info := ((n,e,i.val),edgeIndex (g i))

theorem Ready.take (r : Ready g i.val q c S) (ne : c (g i).1 ≠ c (g i).2) :
    let z := Small.take ((trial g i,q),edgeIndex (colors c (g i)))
    Ready g (i.val+1) z.1 (joined q.1 c (g i)) (insert i S) ∧
      z.2 ≤ 40*Time.width n + 32 := by
  obtain ⟨same,bound,len,fit,process⟩ :=
    fuse_spec r.valid r.fit g i (arrow q.1 c (g i)).1
  have ord : sizeOrder (q.1.2,edgeIndex (colors c (g i))) =
      (edgeIndex (arrow q.1 c (g i)),6) := choose_eq q.1 _
  simp only [Small.take,ord,Cost.bind,frame,appendCell,ret]
  simp only [trial,edgeIndex]
  simp only [instruction] at same bound fit len process
  rw [same]
  refine ⟨r.link ne fit len process,?_⟩
  rw [union,attach_cost]
  omega

theorem Ready.offer (r : Ready g i.val q c S) :
    let z := Small.offer (trial g i,q)
    (∃ c S, Ready g (i.val+1) z.1 c S) ∧ z.2 ≤ 54*Time.width n + 41 := by
  obtain ⟨eq,time⟩ := r.valid.side_spec (g i)
  have p : (trial g i).2 = edgeIndex (g i) := rfl
  simp only [Small.offer,locate,Reduction.ArrayCode.keep,Cost.bind,p,eq,decideEdge,branch,Cost.eq,
    show (edgeIndex (colors c (g i))).1 = (c (g i).1).val from rfl,
    show (edgeIndex (colors c (g i))).2 = (c (g i).2).val from rfl]
  by_cases h : c (g i).1 = c (g i).2
  · simp only [h,decide_true,ite_true,Small.skip,Cost.bind,frame,appendCell,ret]
    exact ⟨⟨_,_,r.skip h⟩,by omega⟩
  have b := mt Fin.ext h
  simp only [b,decide_false,Bool.false_eq_true,ite_false]
  obtain ⟨ok,cost⟩ := r.take h
  exact ⟨⟨_,_,ok⟩,by omega⟩

end GMP.Small
