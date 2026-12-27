import GeneralMatching.Scratch
import Near.Trace.Buffers

/-!
# 前処理と復元の算術記録

頂点と辺の番号を添字にする配列について、各読出しで値が一致することを使う。
作業領域の初期値を変えても算術記録は順序まで一致する。
-/
namespace GM.Double
open WM.Machine
open WM (src dst number)
open WM.Mirror (Map rank Originals originals)
noncomputable section

theorem copies_trace {E : Edges} {s t : Map} (c : Objective) (n k : ℕ)
    (a : WM.Mirror.Agree (ends E) s t) :
    (P.copies k).trace (c,E,n) s = (P.copies k).trace (c,E,n) t := by
  apply Cmd.trace_readMap
  intro e he
  have mem := (clean_spec.mp he).1
  have hl : s (src e) = t (src e) := a _ (mem_ends.mpr (.inl (WM.src_mem mem)))
  have hr : s (dst e) = t (dst e) := a _ (mem_ends.mpr (.inr (WM.dst_mem mem)))
  constructor
  · simp only [copy,label,rank,hl,hr]
  · unfold src at hl
    unfold dst at hr
    simp only [P.copy,WM.Mirror.P.rank,Cmd.trace_bind,
      Cmd.trace_seq,Cmd.trace_read,Cmd.trace_pure,rank,hl,hr]

theorem send_trace {E : Edges} {s t : Map} (c : Objective) (n : ℕ)
    (a : WM.Mirror.Agree (ends E) s t) :
    P.send.trace (c,E,n) s = P.send.trace (c,E,n) t := by
  have l := (copies_eq c n 0 a).1
  have r := (copies_eq c n 1 a).1
  have lt := copies_trace c n 0 a
  have rt := copies_trace c n 1 a
  simp only [P.send,Cmd.trace_bind,Cmd.trace_onInput,Cmd.trace_pure,reading,l,r,lt,rt]

theorem build_trace (c : Objective) (E : Edges) (s t : Map) :
    P.build.trace (c,E) s = P.build.trace (c,E) t := by
  obtain ⟨_,hn,agree⟩ := WM.Mirror.assign_eq (ends E) s t
  have ht := WM.Mirror.assign_trace (ends E) s t
  have hs := send_trace c (layout E t).1 agree
  unfold layout at hs
  simp only [P.build,Cmd.trace_bind,Cmd.trace_onInput,ht,hn,hs]

theorem prepare_trace (c : Objective) (E : Edges) (s t : Scratch) :
    P.prepare.trace (c,E) s = P.prepare.trace (c,E) t := by
  have eq := (build_eq c E s.1 t.1).1
  have bt := build_trace c E s.1 t.1
  let i := (build (c,E) t.1).1
  have pc := (WM.Parallel.collapse_eq ((i.1,i.1),i.2.map orderEdge) s.2.2.2 t.2.2.2).1
  have pt := WM.Parallel.collapse_trace ((i.1,i.1),i.2.map orderEdge) s.2.2.2 t.2.2.2
  have ot := WM.Mirror.originals_trace E s.2.1 t.2.1
  have ot' := WM.Mirror.originals_trace i.2 s.2.2.1 t.2.2.1
  simp only [P.prepare,Cmd.trace_before,Cmd.trace_seq,Cmd.trace_bind,
    Cmd.trace_left,Cmd.trace_right,Cmd.trace_pure,eq,bt,ot]
  rw [ot',pt,pc]

theorem restore_trace {G : Graph} {M : Edges} {s t : Originals ℝ}
    (hs : WM.Mirror.Saved G.split s) (ht : WM.Mirror.Saved G.split t)
    (sub : M ⊆ (ordered G).edges) :
    P.restore.trace M s = P.restore.trace M t := by
  apply Cmd.trace_readMap
  intro e he
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (sub he)
  simp only [order_number,hs _ hx,ht _ hx,Cmd.trace_onInput,Cmd.trace_read]
  exact ⟨trivial,trivial⟩

theorem project_trace {G : Graph} {M : Edges} {c : Objective} {a : WM.Mirror.Index}
    {s t : Originals ℝ} (hs : WM.Mirror.Saved G.split s) (ht : WM.Mirror.Saved G.split t)
    (sub : M ⊆ pack c a G.edges) :
    WM.Mirror.P.project.trace M s = WM.Mirror.P.project.trace M t := by
  apply Cmd.trace_readMap
  intro e he
  obtain ⟨mem,sel⟩ := List.mem_filter.mp he
  obtain ⟨h,eq⟩ := selected hs (by decide) (sub mem) sel
  refine ⟨(read_copy (a:=a) (c:=c) (k:=0) ht h (by decide)).symm.trans
    (congrArg (WM.Mirror.original t) eq),?_⟩
  simp only [WM.Mirror.P.original,Cmd.trace_onInput,Cmd.trace_read]

theorem recover_trace {G : Graph} {M : Edges} {c : Objective} {s : Scratch}
    (t : Scratch) (sub : M ⊆ (coreGraph G c s).edges) :
    P.recover.trace M (prepare (c,G.edges) s).2 =
      P.recover.trace M (prepare (c,G.edges) t).2 := by
  let A := graph c (ranked G s.1)
  let B := graph c (ranked G t.1)
  have eq : A = B := Graph.input_injective (build_eq c G.edges s.1 t.1).1
  have left := WM.Mirror.stored A.split s.2.2.1
  have right : WM.Mirror.Saved A.split (originals B.edges t.2.2.1) :=
    eq.symm ▸ WM.Mirror.stored B.split t.2.2.1
  have le : M ⊆ (ordered A).edges := sub.trans List.filter_sublist.subset
  obtain ⟨rest,mem,_⟩ := restore_eq left right le
  have rt := restore_trace left right le
  have pt := project_trace (a:=layout G.edges s.1) (c:=c)
    (WM.Mirror.stored G.split s.2.1) (WM.Mirror.stored G.split t.2.1) mem
  simp only [P.recover,Cmd.trace_seq,Cmd.trace_left,Cmd.trace_right,reading]
  erw [rt,rest,pt]
  rfl

end
end GM.Double

