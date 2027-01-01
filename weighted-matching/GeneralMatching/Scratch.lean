import GeneralMatching.Reduction
import WeightedMatching.Independence.Mirror
import WeightedMatching.Independence.Parallel

/-!
# 初期作業領域からの独立性

頂点の番号付けと平行辺の選別には初期化済みのセルだけを使う。
逆変換も選んだ辺の番号だけを読む。本体の入力と初期状態が同じなら、
出力と実行時間は前処理の作業領域の初期値によらない。
-/
namespace GM
open WM.Machine WM.Machine.Code
open WM (src dst number)
open WM.Mirror (Map rank Originals originals project select)
noncomputable section

theorem Graph.input_injective : Function.Injective Graph.input := by
  rintro ⟨n,E,_,_⟩ ⟨m,F,_,_⟩ h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
  rfl

namespace Double

theorem copies_eq {E : Edges} {s t : Map} (c : Objective) (n k : ℕ)
    (a : WM.Mirror.Agree (ends E) s t) :
    (clean E).map (copy c (n,s) k) = (clean E).map (copy c (n,t) k) ∧
      (P.copies k).time (c,E,n) s = (P.copies k).time (c,E,n) t := by
  have eq (e : Edge) (he : e ∈ clean E) : copy c (n,s) k e = copy c (n,t) k e := by
    have mem := (clean_spec.mp he).1
    simp only [copy,label,rank,a _ (mem_ends.mpr (.inl (WM.src_mem mem))),
      a _ (mem_ends.mpr (.inr (WM.dst_mem mem)))]
  refine ⟨List.map_congr_left eq,?_⟩
  apply Cmd.readMap_eq
  intro e he
  refine ⟨eq _ he,?_⟩
  unfold P.copy P.offset WM.Mirror.P.rank; mirror_time

theorem send_eq {E : Edges} {s t : Map} (c : Objective) (n : ℕ)
    (a : WM.Mirror.Agree (ends E) s t) :
    pack c (n,s) E = pack c (n,t) E ∧ P.send.time (c,E,n) s = P.send.time (c,E,n) t := by
  obtain ⟨l,lt⟩ := copies_eq c n 0 a
  obtain ⟨r,rt⟩ := copies_eq c n 1 a
  refine ⟨by simp only [pack,l,r],?_⟩
  simp only [P.send,Cmd.time_bind,Cmd.time_onInput,Cmd.time_pure,reading,l,r,lt,rt]

theorem build_eq (c : Objective) (E : Edges) (s t : Map) :
    (build (c,E) s).1 = (build (c,E) t).1 ∧
      P.build.time (c,E) s = P.build.time (c,E) t := by
  obtain ⟨ht,hn,agree⟩ := WM.Mirror.assign_eq (ends E) s t
  obtain ⟨eq,tm⟩ := send_eq c (layout E t).1 agree
  change (layout E s).1 = (layout E t).1 at hn
  constructor
  · refine Prod.mk_inj.mpr ⟨congrArg (2*·) hn,?_⟩
    change pack c ((layout E s).1,(layout E s).2) E = pack c (layout E t) E
    rw [hn]; exact eq
  · unfold P.build; mirror_time
    unfold layout at hn tm
    rw [ht,hn,tm]

theorem prepared_eq (c : Objective) (E : Edges) (s t : Scratch) :
    (prepare (c,E) s).1 = (prepare (c,E) t).1 ∧
      P.prepare.time (c,E) s = P.prepare.time (c,E) t := by
  obtain ⟨eq,bt⟩ := build_eq c E s.1 t.1
  let i := (build (c,E) t.1).1
  obtain ⟨p,pt⟩ := WM.Parallel.collapse_eq ((i.1,i.1),i.2.map orderEdge) s.2.2.2 t.2.2.2
  refine ⟨?_,?_⟩
  · simp only [prepare,eq]; exact congrArg (i.1,·) p
  · have ot := WM.Mirror.originals_eq E s.2.1 t.2.1
    have ot' := WM.Mirror.originals_eq i.2 s.2.2.1 t.2.2.1
    unfold P.prepare; mirror_time
    rw [eq,bt,ot,ot',pt]

theorem restore_eq {G : Graph} {M : Edges} {s t : Originals ℝ}
    (hs : WM.Mirror.Saved G.split s) (ht : WM.Mirror.Saved G.split t)
    (sub : M ⊆ (ordered G).edges) :
    restore s M = restore t M ∧ restore t M ⊆ G.edges ∧
      P.restore.time M s = P.restore.time M t := by
  have read (e) (he : e ∈ M) : s (number e) = t (number e) ∧ t (number e) ∈ G.edges := by
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (sub he)
    rw [order_number,hs _ hx,ht _ hx]
    exact ⟨rfl,hx⟩
  refine ⟨List.map_congr_left (fun e he => (read _ he).1),?_,?_⟩
  · intro y hy
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hy
    exact (read e he).2
  · apply Cmd.readMap_eq
    intro e he
    exact ⟨(read _ he).1,by mirror_time⟩

theorem project_eq {G : Graph} {M : Edges} {c : Objective} {a : WM.Mirror.Index}
    {s t : Originals ℝ} (hs : WM.Mirror.Saved G.split s) (ht : WM.Mirror.Saved G.split t)
    (sub : M ⊆ pack c a G.edges) :
    project 0 s M = project 0 t M ∧
      WM.Mirror.P.project.time M s = WM.Mirror.P.project.time M t := by
  have read (e) (he : e ∈ M.filter (select 0)) :
      WM.Mirror.original s e = WM.Mirror.original t e := by
    obtain ⟨mem,sel⟩ := List.mem_filter.mp he
    obtain ⟨h,eq⟩ := selected hs (by decide) (sub mem) sel
    exact (read_copy (a:=a) (c:=c) (k:=0) ht h (by decide)).symm.trans
      (congrArg (WM.Mirror.original t) eq)
  refine ⟨List.map_congr_left read,?_⟩
  apply Cmd.readMap_eq
  intro e he
  refine ⟨read e he,?_⟩
  unfold WM.Mirror.P.original; mirror_time

theorem recover_eq {G : Graph} {M : Edges} {c : Objective} {s : Scratch}
    (t : Scratch) (sub : M ⊆ (coreGraph G c s).edges) :
    (recover M (prepare (c,G.edges) s).2).1 = (recover M (prepare (c,G.edges) t).2).1 ∧
      P.recover.time M (prepare (c,G.edges) s).2 = P.recover.time M (prepare (c,G.edges) t).2 := by
  let A := graph c (ranked G s.1)
  let B := graph c (ranked G t.1)
  have eq : A = B := Graph.input_injective (build_eq c G.edges s.1 t.1).1
  have left := WM.Mirror.stored A.split s.2.2.1
  have right : WM.Mirror.Saved A.split (originals B.edges t.2.2.1) :=
    eq.symm ▸ WM.Mirror.stored B.split t.2.2.1
  have le : M ⊆ (ordered A).edges := sub.trans List.filter_sublist.subset
  obtain ⟨rest,mem,rt⟩ := restore_eq left right le
  obtain ⟨proj,pt⟩ := project_eq (a:=layout G.edges s.1) (c:=c)
    (WM.Mirror.stored G.split s.2.1) (WM.Mirror.stored G.split t.2.1) mem
  constructor
  · exact (congrArg (project 0 (originals G.edges s.2.1)) rest).trans proj
  · unfold P.recover; mirror_time
    erw [rt,rest,pt]; rfl

end Double

namespace Reduction
open Double

theorem H_eq {σ : Type} (G : Graph) (c : Objective) (s t : Work σ) :
    H G c s = H G c t :=
  Graph.input_injective (prepared_eq c G.edges s.1 t.1).1

variable {σ A : Type} {f : Core σ A}

def EqualAt (p : Cmd ℝ f) (i : GM.Input) (a : A) (s t : σ) :=
  (p.run (i,a) s).val.1 = (p.run (i,a) t).val.1 ∧ p.time (i,a) s = p.time (i,a) t

theorem optimizer_eq (p : Cmd ℝ f) {G : Graph} {c : Objective} {a : A}
    {s : Work σ} (t : Work σ) (same : EqualAt p (H G c s).input a s.2 t.2)
    (sub : (p.run ((H G c s).input,a) s.2).val.1 ⊆ (H G c s).edges) :
    (optimize f (c,G.input,a) s).1 = (optimize f (c,G.input,a) t).1 ∧
      (optimizer p).time (c,G.input,a) s = (optimizer p).time (c,G.input,a) t := by
  rw [Cmd.value] at sub
  change (f ((prepare (c,G.edges) s.1).1,a) s.2).1 ⊆ (coreGraph G c s.1).edges at sub
  obtain ⟨out,rt⟩ := recover_eq t.1 sub
  obtain ⟨inp,pt⟩ := prepared_eq c G.edges s.1 t.1
  change EqualAt p (prepare (c,G.edges) s.1).1 a s.2 t.2 at same
  obtain ⟨v,w⟩ := same
  rw [Cmd.value,Cmd.value] at v
  constructor
  · simp only [optimize,Graph.input,←inp,←v,out]
  · unfold optimizer; mirror_time
    simp only [Graph.input,←inp,←v,w,pt,rt]

theorem program_eq (p : Cmd ℝ f) {G : Graph} {a b : A} {s : Store σ} (t : Store σ)
    (same₁ : EqualAt p (H G (cardBonus G.edges) s.1).input a s.1.2 t.1.2)
    (same₂ : EqualAt p (H G ordinary s.2).input b s.2.2 t.2.2)
    (left : goodAt p G a s.1 (cardBonus G.edges)) (right : goodAt p G b s.2 ordinary) :
    ((program p).run (G.input,a,b) s).val.1 = ((program p).run (G.input,a,b) t).val.1 ∧
    ((program p).run (G.input,a,b) s).time = ((program p).run (G.input,a,b) t).time := by
  obtain ⟨l,lt⟩ := optimizer_eq p (G:=G) (c:=cardBonus G.edges) (a:=a) (s:=s.1) t.1 same₁ left.1.sub
  obtain ⟨r,rt⟩ := optimizer_eq p (G:=G) (c:=ordinary) (a:=b) (s:=s.2) t.2 same₂ right.1.sub
  constructor
  · simp only [Cmd.value,solve,Graph.input] at l r ⊢
    rw [l,r]
  · change (program p).time _ _ = (program p).time _ _
    unfold program; mirror_time
    simp only [Graph.input,cardBonus,ordinary] at l lt rt ⊢
    rw [l,lt,rt]

end Reduction

end
end GM
