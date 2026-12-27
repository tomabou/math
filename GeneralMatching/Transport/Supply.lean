import GeneralMatching.Transport.Fractional
import WeightedMatching.Engine.Loop

/-!
付録 A.2 の利得。動的グラフ本体は WM.Engine を用いる。初期利得と
不変式を一般の供給列に変更する。問合せ時の実行可能性は保存した
分数解から各回で導く。
-/
namespace GM.Trans
open WM WM.Root WM.Scale
open Flow (Changes applyAll effect)
open Finset (sum_image sum_congr mem_image_of_mem)
noncomputable section

abbrev Net := Instance ℝ

def sys (G : Net) (d : Changes) : Scale.System Item Biprice :=
  { bipartite G with demand := fun z => effect (Direct.merge z) d }

def GainInv (G : Net) (d : Changes) (n : ℕ) (S : Root.State) (g : Save.Gains) :=
  ∀ z, Flow.gain n g z = (sys G d).gain S.live S.w (Direct.split z)

def gains (n : ℕ) (d : Changes) (l : Oracle.Arcs) : Save.Gains :=
  applyAll n .empty (d ++ shifts (0-1) l)

variable {G : Net} {d : Changes} {S T : Root.State} {n w L M K : ℕ}
  {g : Save.Gains} {x : Vec Item} {opt : Biprice} {q : Oracle.Q} {y : Oracle.Answer}

theorem merge_split (z : Vec ℕ) : Direct.merge (Direct.split z) = z := by
  funext i
  simp only [Direct.merge,Direct.split,Direct.left,Direct.right]
  split <;> congr 1 <;> omega

theorem init_gain (a : Layout G n w L M K) (hd : Flow.legal n d) :
    GainInv G d n (Scale.State.start (sys G d)) (gains n d (Root.graph G.r G.edges)) := by
  intro z
  have hl := Flow.legal_append.mpr ⟨hd,shifts_legal (a.linear (List.Subset.refl _)) (0-1)⟩
  have nil : Flow.gain n .empty z = 0 := by simp [Flow.gain,dot,Gain.price,Trie.price,Trie.lookup]
  rw [gains,Flow.plus_all hl,nil,zero_add,Flow.effect_append,shifts_effect,
    graph_sum G _ G.nodup]
  simp only [System.gain,sys,merge_split,Scale.State.start,dot,one_mul,zero_sub,neg_mul]
  rfl

theorem GainInv.update (h : GainInv G d n S g) (a : Layout G n w L M K)
    (hs : Valid (bipartite G) M K S) (ht : Valid (bipartite G) M K T)
    {p : Delta.Edits} (hd : Delta.Valid (Root.image G.r S) (Root.image G.r T) p) :
    GainInv G d n T (applyAll n g (balance p)) := by
  intro z
  rw [Flow.plus_all (a.legal hs ht hd).legal,h,difference hd,paint_sum a.simple hs.sub,
    paint_sum a.simple ht.sub,System.gain,System.gain]
  simp only [sys]
  abel

theorem GainInv.asked (h : GainInv G d n S g) (simple : Simple G)
    (sub : S.live ⊆ (sys G d).edges) (c : Fractional.Certificate (sys G d) M x opt)
    (keep : Fractional.Keeps (sys G d) x S.live) :
    Oracle.Asked (Root.image G.r S) n g := by
  classical
  have hi := Root.injective simple sub
  let back := Function.invFunOn (paint G.r S) (S.live : Set Item)
  have he : ∀ e ∈ S.live, back (paint G.r S e) = e := by
    intro e he
    exact hi.leftInvOn_invFunOn he
  refine ⟨fun u => x (back u)-u.2, fun z => ?_⟩
  rw [h,c.gain sub keep,dot,dot,Root.image,sum_image hi]
  refine sum_congr rfl fun e hmem => ?_
  simp only [he e hmem]
  rfl

structure Reply (G : Net) (d : Changes) (K : ℕ) (S : Root.State)
    (q : Oracle.Q) (y : Oracle.Answer) : Prop where
  spec : Scale.Answer (sys G d) K S (view q)
  val : y.1 = q.gamma
  gain : y.2.1 = (sys G d).gain S.live S.w (Direct.split q.d)
  cost : y.2.2.1 = q.J
  nn : 0 ≤ q.gamma

theorem GainInv.answer (h : GainInv G d n S g) (a : Layout G n w L M K)
    (hv : Valid (bipartite G) M K S) {k : ℝ} (hk : k ≤ K)
    (hy : Oracle.Reply (Root.image G.r S) n g k q y) : Reply G d K S q y := by
  have hp := (a.allowed hv).toRegular.pos
  have strong := hy.oracle.weaken hp hk
  have price := strong.price
  have cut := strong.cut
  have hc : y.2.1=Flow.gain n g q.d := congrArg (fun t : Oracle.Answer => t.2.1) hy.value
  refine ⟨⟨⟨(res_eq a.simple hv.sub q.p).symm.trans_le price.upper,?_⟩,
    ⟨cut.pos,cut.nonneg.trans_eq (h q.d),(tv_eq a.simple hv.sub q.d).symm.trans_le cut.upper,?_⟩⟩,
    congrArg Prod.fst hy.value,hc.trans (h q.d),congrArg (fun t : Oracle.Answer => t.2.2.1) hy.value,
    (hp.R _).trans price.upper⟩
  · intro z
    have hs := price.approx (Direct.merge z)
    rw [res_eq a.simple hv.sub,Direct.split_merge] at hs
    exact hs
  · intro z
    have hs := cut.approx (Direct.merge z)
    rw [h,h,tv_eq a.simple hv.sub,Direct.split_merge] at hs
    exact hs

theorem Reply.pulse {o : Cable.Output} {s : Cable.Scene} {b h : ℕ}
    (r : Reply G d K S q o.1) (dl : Cable.Delivers b w 0 h s (Root.image G.r S) q o)
    (simple : Simple G) (hv : S.live ⊆ (sys G d).edges) (hb : 0 < b)
    (hk : (1:ℝ) ≤ K) (hp : 0 < q.gamma) (M : ℕ) :
    let z := Root.choose K o
    Cable.Legal w 0 h z.2 ∧
    Batch.Pulse (sys G d) M K (Forest.colors b h) S (view q) (sent G.r b s z) := by
  let z := Root.choose K o
  let D := Batch.times z.1 (Cable.read (Cable.decode b 0 s z.2))
  have move : Cable.Legal w 0 h z.2 ∧ ∃ v, Batch.Motion (Atlas.net (Root.image G.r S)) v
      (eta K) D ∧ ∀ e ∈ S.live, v (paint G.r S e) = target (sys G d) K S (view q) e := by
    simp only [D,z,Root.choose,r.val,r.cost,r.gain,decide_eq_true_eq,zero_sub]
    split
    · next hh =>
      refine ⟨dl.second,_,dl.cut.2.normalize_neg (eta_pos hk).le r.spec.cut.pos,fun e _ => ?_⟩
      simp only [target,view,if_pos hh]
      rfl
    · next hh =>
      refine ⟨dl.first,_,dl.price.2.normalize (eta_pos hk).le hp,fun e _ => ?_⟩
      simp only [target,view,if_neg hh]
      rfl
  obtain ⟨legal,v,motion,realises⟩ := move
  have readout (e : Item) : Batch.Tick.total (Forest.colors b h) (sent G.r b s z e) =
      D (paint G.r S e) := Forest.message_total hb legal s z.1 _
  refine ⟨legal,fun _ _ _ _ => Forest.message_good ..,?_,?_⟩
  · have cost := motion.spent
    change (∑ a ∈ Root.image G.r S, a.2*(D a).mass) ≤ _ at cost
    rw [Root.image,sum_image (Root.injective simple hv)] at cost
    simpa only [z,Batch.load,dot,readout,paint,arc] using cost
  · apply le_of_eq_of_le (b := (0:ℝ)) _ (by unfold tol; positivity)
    apply Finset.sum_eq_zero
    intro e he
    have eq : (D (paint G.r S e)).net = v (paint G.r S e) :=
      motion.val _ (mem_image_of_mem _ he)
    change |(Batch.Tick.total (Forest.colors b h) (sent G.r b s z e)).net - _| = 0
    rw [readout,eq,realises e he,sub_self,abs_zero]

end
end GM.Trans
