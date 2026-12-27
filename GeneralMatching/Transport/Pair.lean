import GeneralMatching.Transport.Single
import GeneralMatching.Transport.Lex

/-! 第一費用で削除してから第二費用で最適化する。実行間で共有するのは
生存辺および入力の供給・費用表のみ。 -/
namespace GM.Trans
open WM WM.Root WM.BinaryNear WM.Machine WM.Machine.Code
open WM.Flow (Changes)
open FlowLP (Optimal LexOpt cost)
noncomputable section

variable {U L q : ℕ} {d : Changes} {l m : ListE} {t : Near.Plan}

theorem outer (good : Near.Good t L) (h : Data L q U d l)
    (g : Data L q U d m) (sub : m ⊆ l) :
    ∃ x, Optimal front back m.toFinset (rhs U d) wt x ∧
      ∀ i ∈ l, Leaves.val L q (solve t (L,q,d,m)) i = normalized U (lift0 m x) i := by
  obtain ⟨ok,hf,sub',opt,_⟩ := forest_spec good g
  obtain ⟨x,bal⟩ := ok.feasible.exists_bal
  have big : 1 ≤ L := by have := good.large; omega
  have sol := Leaves.solve_spec h big (sub'.trans sub) (ok.numbered.of_map _) hf bal
  refine ⟨_,opt _ bal,fun i hi => ?_⟩
  have eq : lift0 m (lift0 (forest t (L,q,d,m)) x) i = lift0 (forest t (L,q,d,m)) x i := by
    by_cases hm : i ∈ m
    · simp [lift0,hm]
    · simp [lift0,hm,show i ∉ forest t (L,q,d,m) from fun hi => hm (sub' hi)]
  unfold normalized
  rw [eq]
  exact sol i hi

theorem relabel_solve (good : Near.Good t L) (h : Data L q U d l)
    (g : Data L q U d m) (sub : m ⊆ l) (w : Item → ℝ) :
    ∃ x, Optimal front back m.toFinset (rhs U d) w x ∧
      ∀ i ∈ l, Leaves.val L q (solve t (L,q,d,m.map (tag w))) i = normalized U (lift0 m x) i := by
  obtain ⟨x,hx,sol⟩ := outer good (h.relabel w) (g.relabel w) (List.map_subset _ sub)
  refine ⟨fun i => x (tag w i),⟨pull g.numbered w hx.bal,?_⟩,?_⟩
  · intro y hy
    obtain ⟨z,hz,eq⟩ := push g.numbered w hy
    have best := hx.min z hz
    rw [label_sum g.numbered,label_sum g.numbered] at best
    apply best.trans_eq
    exact Finset.sum_congr rfl (fun i hi => by
      change (z (tag w i):ℝ) * w i = _
      rw [eq i (List.mem_toFinset.mp hi)])
  · intro i hi
    have eq : tag w i ∈ m.map (tag w) ↔ i ∈ m := by
      refine ⟨fun hmem => ?_,fun hm => List.mem_map_of_mem hm⟩
      obtain ⟨j,hj,he⟩ := List.mem_map.mp hmem
      have num := congrArg number he
      have hh := List.inj_on_of_nodup_map h.numbered (sub hj) hi num
      exact hh ▸ hj
    have val := sol _ (List.mem_map_of_mem (f:=tag w) hi)
    simp only [normalized,lift0,eq] at val
    exact val

theorem first_face (good : Near.Good t L) (h : Data L q U d l) :
    let m := reduce t (L,q,d,l)
    Data L q U d m ∧ m.Sublist l ∧
    (∀ x, Optimal front back l.toFinset (rhs U d) wt x → Bal U d m x ∧
      ∀ w, cost m.toFinset x w = cost l.toFinset x w) ∧
    (∀ x, Bal U d m x → Optimal front back l.toFinset (rhs U d) wt (lift0 m x)) ∧
    (P.reduce t).time (L,q,d,l) ≤ Near.cost t L+Near.setupFee t L := by
  obtain ⟨x,opt⟩ := h.opt
  obtain ⟨sub,keep,⟨p,flat⟩,ht⟩ := h.cut good opt
  let m := reduce t (L,q,d,l)
  have hs : m.toFinset ⊆ l.toFinset :=
    fun _ hi => List.mem_toFinset.mpr (sub.subset (List.mem_toFinset.mp hi))
  have all (y) (hy : Optimal front back l.toFinset (rhs U d) wt y) :
      FlowLP.Supported l.toFinset m.toFinset y :=
    fun _ hi ne => List.mem_toFinset.mpr ((h.cut good hy).2.1 _ (List.mem_toFinset.mp hi) ne)
  have saved := restrict_bal sub.subset opt.bal keep
  refine ⟨h.sub sub ⟨x,saved⟩,sub,fun y hy =>
    ⟨(all y hy).restrict hs hy.bal,(all y hy).cost_eq hs⟩,?_,ht⟩
  intro y hy
  have eq (z) (hz : Bal U d m z) : cost m.toFinset z wt = rhs U d p :=
    (FlowLP.cost_eq (fun i hi _ => (flat i (List.mem_toFinset.mp hi)).symm)).trans (hz p)
  refine ⟨lift_bal sub.subset hy,fun z hz => ?_⟩
  apply le_trans _ (opt.min z hz)
  rw [lift_cost sub.subset,← (all x opt).cost_eq hs,eq _ hy,eq _ saved]

abbrev Duo := Task × Leaves.Bank

def pair (t : Near.Plan) (i : Duo) :=
  solve t (i.1.1,i.1.2.1,i.1.2.2.1,
    (reduce t i.1).map (tag (Leaves.val i.1.1 i.1.2.1 i.2)))

namespace P

def value : Code ℝ (fun i : (ℕ × ℕ) × Leaves.Bank × Item =>
    Leaves.val i.1.1 i.1.2 i.2.1 i.2.2) :=
  (((nat 2).binary arg.fst.fst .mulI).pair
    (arg.snd.fst.pair ((arg.fst.snd.pair arg.snd.snd).seq Root.P.address))).seq Trie.P.price

def repaint : Code ℝ (fun i : (ℕ × ℕ) × Leaves.Bank × ListE =>
    i.2.2.map (tag (Leaves.val i.1.1 i.1.2 i.2.1))) :=
  arg.snd.snd.map
    ((((arg.fst.fst.pair (arg.fst.snd.fst.pair arg.snd)).seq value).pair arg.snd).seq BinaryNear.P.edit)

def pair (t : Near.Plan) : Code ℝ (Trans.pair t) :=
  let q := arg.fst.snd.fst
  let L := arg.fst.fst
  let m := ((L.pair q).pair (arg.snd.pair (arg.fst.seq (P.reduce t)))).seq repaint
  (L.pair (q.pair (arg.fst.snd.snd.fst.pair m))).seq (P.solve t)

theorem value_time (L q : ℕ) (bank : Leaves.Bank) (e : Item) :
    value.time ((L,q),bank,e) ≤ 302*L+180 := by
  have hv := Trie.P.price_time (2*L) bank (address q e)
  unfold value Root.P.address
  scalar_time
  rw [nat_time]
  omega

theorem repaint_time (L q : ℕ) (bank : Leaves.Bank) (l : ListE) :
    repaint.time ((L,q),bank,l) ≤ (302*L+350)*l.length+20 := by
  unfold repaint
  apply le_trans (map_le _ _ _ (302*L+300) ?_)
  · scalar_time; simp only [Nat.add_mul]; omega
  · intro i _
    have := value_time L q bank i
    have := BinaryNear.P.edit_time (Leaves.val L q bank i,i)
    scalar_time
    omega

end P

def pairFee (t : Near.Plan) (L : ℕ) :=
  Near.cost t L + Near.setupFee t L + fee t L + (302*L+350)*2^L + 200

theorem pair_spec (good : Near.Good t L) (h : Data L q U d l) (bank : Leaves.Bank) :
    (∃ x, LexOpt front back l.toFinset (rhs U d) wt (Leaves.val L q bank) x ∧
      ∀ i ∈ l, Leaves.val L q (pair t ((L,q,d,l),bank)) i = normalized U x i) ∧
    (P.pair t).time ((L,q,d,l),bank) ≤ pairFee t L := by
  obtain ⟨g,sub,project,extend,cost₁⟩ := first_face good h
  let w := Leaves.val L q bank
  obtain ⟨x,opt,vals⟩ := relabel_solve good h g sub.subset w
  refine ⟨⟨_,⟨extend _ opt.bal,?_⟩,vals⟩,?_⟩
  · intro y hy
    rw [lift_cost sub.subset,← (project y hy).2]
    exact opt.min _ (project y hy).1
  · have cost₂ := (solve_spec good (g.relabel w)).2
    have cost₃ := (P.repaint_time L q bank (reduce t (L,q,d,l))).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ g.length) _)
    unfold P.pair pairFee
    dsimp only [w] at cost₂
    scalar_time
    omega

theorem pair_bound (t : Near.Plan) : Growth.Bound t.D t.degree (pairFee t) := by
  have fee₁ := (Near.cost_bound t).add (Near.setup_bound t)
  have recolor := (((Growth.Bound.log t.D).times 302).plus 350).mul (Chain.pow_bound t.Dpos)
  exact (((fee₁.add (fee_bound t)).add recolor).plus 200).cast (by unfold Near.Plan.degree; omega)

end
end GM.Trans
