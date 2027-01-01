import GeneralMatching.Transport.Feasible

/-! 費用だけを変えた絞り込みを元の辺の部分リストへ戻す。 -/
namespace GM.Trans
open WM WM.Root WM.BinaryNear
open WM.Flow (Changes)
open FlowLP (Balanced cost grad Optimal)
noncomputable section

variable {U L q : ℕ} {d : Changes} {l m : ListE} {e : Item} {x : Item → ℕ}
    {t : Near.Plan}

def tag (c : Item → ℝ) (e : Item) := edit (c e) e

theorem label_sum (hn : (l.map number).Nodup) (c : Item → ℝ)
    (y : Item → ℕ) (w : Item → ℝ) :
    cost (l.map (tag c)).toFinset y w =
      cost l.toFinset (fun e => y (tag c e)) (fun e => w (tag c e)) := by
  have hn' : ((l.map (tag c)).map number).Nodup := by rw [List.map_map]; exact hn
  unfold cost
  rw [List.sum_toFinset _ (hn'.of_map _),List.sum_toFinset _ (hn.of_map _),List.map_map]
  rfl

theorem pull (hn : (l.map number).Nodup) (c : Item → ℝ) (hy : Bal U d (l.map (tag c)) x) :
    Bal U d l (fun e => x (tag c e)) := by
  intro z
  exact (label_sum hn c x (grad front back z)).symm.trans (hy _)

theorem push (hn : (l.map number).Nodup) (c : Item → ℝ) (hx : Bal U d l x) :
    ∃ y, Bal U d (l.map (tag c)) y ∧ ∀ i ∈ l, y (tag c i) = x i := by
  have inj : Set.InjOn (tag c) (l.toFinset : Set Item) := by
    intro i hi j hj eq
    have en := congrArg number eq
    exact List.inj_on_of_nodup_map hn (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj) en
  let y := fun i => x (Function.invFunOn (tag c) (l.toFinset : Set Item) i)
  have at_i : ∀ i ∈ l, y (tag c i) = x i := fun i hi =>
    congrArg x (inj.leftInvOn_invFunOn (List.mem_toFinset.mpr hi))
  refine ⟨y,?_,at_i⟩
  intro z
  rw [label_sum hn, ← hx z]
  refine Finset.sum_congr rfl fun i hi => ?_
  change (y (tag c i):ℝ) * grad front back z i = _
  rw [at_i i (List.mem_toFinset.mp hi)]

theorem Data.relabel (h : Data L q U d l) (c : Item → ℝ) : Data L q U d (l.map (tag c)) := by
  refine ⟨by rw [List.map_map]; exact h.numbered,?_,by rw [List.map_map]; exact h.simple,
    by rw [List.length_map]; exact h.size,h.pos,h.unit,h.legal,h.lengthD,?_,?_⟩
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact h.limits j hj
  · obtain ⟨y,hy⟩ := h.feasible.exists_bal
    obtain ⟨z,hz,_⟩ := push h.numbered c hy
    exact ⟨z,hz⟩
  · intro y hy i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact h.feasible.cap _ (pull h.numbered c hy) j hj

def filtered (L q : ℕ) (m l : ListE) :=
  l.filter (keepAt L q (Trie.mask (2*L) (m.map (address q))))

theorem Data.filtered_mem (h : Data L q U d l) {c : Item → ℝ}
    (sub : m.Sublist (l.map (tag c))) (hi : e ∈ l) :
    keepAt L q (Trie.mask (2*L) (m.map (address q))) e = true ↔ tag c e ∈ m := by
  have g := h.relabel c
  have fits : Trie.Fits (2*L) (m.map (address q)) := by
    intro i hv
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hv
    exact g.key (sub.subset hj)
  rw [keepAt,Trie.member_mask fits (h.key hi)]
  constructor
  · intro hv
    obtain ⟨j,hj,eq⟩ := List.mem_map.mp hv
    have hh : j = tag c e := List.inj_on_of_nodup_map g.simple (sub.subset hj)
      (List.mem_map_of_mem hi) eq
    exact hh ▸ hj
  · intro hv
    exact List.mem_map.mpr ⟨tag c e,hv,rfl⟩

theorem Data.restored (h : Data L q U d l) {c : Item → ℝ} (sub : m.Sublist (l.map (tag c)))
    (bal : Bal U d (l.map (tag c)) x)
    (keep : ∀ e ∈ l.map (tag c), x e ≠ 0 → e ∈ m) :
    Data L q U d (filtered L q m l) := by
  have saved (i : Item) (hi : i ∈ l) (hn : x (tag c i) ≠ 0) : i ∈ filtered L q m l :=
    List.mem_filter.mpr ⟨hi,(h.filtered_mem sub hi).mpr (keep _ (List.mem_map_of_mem hi) hn)⟩
  have hs : (filtered L q m l).Sublist l := List.filter_sublist
  exact h.sub hs ⟨_,restrict_bal hs.subset (pull h.numbered c bal) saved⟩

theorem Data.test (h : Data L q U d l) (good : Near.Good t L) (c : Item → ℝ) :
    let m := reduce t (L,q,d,l.map (tag c))
    Data L q U d (filtered L q m l) ∧ (∃ p, ∀ e ∈ filtered L q m l, gap p e = c e) ∧
    m.length ≤ 2^L ∧ (P.reduce t).time (L,q,d,l.map (tag c)) ≤ Near.cost t L+Near.setupFee t L := by
  have g := h.relabel c
  obtain ⟨x,hx⟩ := g.opt
  obtain ⟨hs,keep,⟨p,hp⟩,time⟩ := g.cut good hx
  refine ⟨h.restored hs hx.bal keep,⟨p,?_⟩,hs.length_le.trans g.length,time⟩
  intro i hi
  obtain ⟨hl,hk⟩ := List.mem_filter.mp hi
  exact hp _ ((h.filtered_mem hs hl).mp hk)

variable {z : Split}

def testCost (q : ℕ) (z : Split) (u : Trial) (i : Item) : ℝ :=
  if i ∈ z.1 then 0 else color q u i

def check (t : Near.Plan) (L q : ℕ) (d : Changes) (z : Split) (u : Trial) :=
  retained L q (reduce t (L,q,d,prices q u z)) z

theorem Data.checked (h : Data L q U d (all z)) (good : Near.Good t L) (u : Trial) :
    let m := reduce t (L,q,d,prices q u z)
    let y := check t L q d z u
    Data L q U d (all y) ∧ Witness q u y ∧ m.length ≤ 2^L ∧
      (P.reduce t).time (L,q,d,prices q u z) ≤ Near.cost t L+Near.setupFee t L := by
  have left (e : Item) (he : e ∈ z.1) : testCost q z u e = 0 := if_pos he
  have right (e : Item) (he : e ∈ z.2) : testCost q z u e = color q u e :=
    if_neg (fun hn => (List.nodup_append.mp (h.numbered.of_map _)).2.2 e hn e he rfl)
  have eq : (all z).map (tag (testCost q z u)) = prices q u z := by
    rw [all,List.map_append,prices]
    exact congrArg₂ List.append
      (List.map_congr_left (fun i hi => by rw [tag,left i hi]))
      (List.map_congr_left (fun i hi => by simp only [tag,right i hi]))
  have cuts := h.test good (testCost q z u)
  rw [eq] at cuts
  obtain ⟨hd,⟨p,hp⟩,hm,ht⟩ := cuts
  refine ⟨by rw [check,retained_all]; exact hd,⟨p,?_,?_⟩,hm,ht⟩
  · intro i hi
    have inY : i ∈ all (check t L q d z u) := List.mem_append.mpr (.inl hi)
    rw [check,retained_all] at inY
    exact (hp i inY).trans (left i ((retained_refines _ _ _ z).1 hi))
  · intro i hi
    have inY : i ∈ all (check t L q d z u) := List.mem_append.mpr (.inr hi)
    rw [check,retained_all] at inY
    exact (hp i inY).trans (right i ((retained_refines _ _ _ z).2 hi))

end
end GM.Trans
