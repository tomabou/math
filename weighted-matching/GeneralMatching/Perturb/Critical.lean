import GeneralMatching.Perturb.Pattern

/-! 補題 9 の結論。検査に失敗した更新では一個の乱数が観測値で一意に決まる。 -/
namespace GM
open Finset Coins
open scoped BigOperators
noncomputable section
variable {Q : Graph} {F : Tree} {G : Network} {K : Cycles}
  {A R U T : Nodes} {i j e n : ℕ}

theorem Prepared.spanning (d : Prepared F G K R A) (hA : ∀ i ∈ A, i < 2*n)
    (h : F.Keep U) (sub : T ⊆ G.E) (ext : Loopless (upper h.prune G.toEnds) T)
    (every : ∀ r, Represent (upper h.prune G.toEnds) T (pattern F G.toEnds n R A U r)) :
    Independent (upper h.prune G.toEnds) T := by
  intro w
  obtain ⟨p,hp,hzero⟩ := d.free (slice T w)
  let r : ℕ → ℝ := fun i => if i < 2*n then p i else
    w (i-2*n) - charge F G.toEnds p (i-2*n)
  have h1 (e) (he : e ∈ T) :
      extraCost n R r e + charge F G.toEnds p e = w e := by
    by_cases hr : e ∈ R
    · rw [extraCost,if_pos hr,hp _ hr,slice,if_pos he,zero_add]
    · rw [extraCost,if_neg hr]
      simp [r,Nat.not_lt.mpr (Nat.le_add_right (2*n) e)]
  have h2 (e) : changes F G.toEnds U (slice A r) e = changes F G.toEnds U p e := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
    by_cases ha : i ∈ A
    · simp [slice,ha,r,hA i ha]
    · rw [slice,if_neg ha,hzero _ (h.branch_removed hi hn) ha]
  have hidden (e) (he : e ∈ links h.prune K) : charge h.prune G.toEnds p e = 0 := by
    have hn : e ∉ T := fun t => (d.restrict h).internal he (ext _ t)
    have hr : e ∈ R := by
      obtain ⟨j,hj,hm⟩ := mem_links.mp he
      rw [h.prune_branch] at hj
      exact d.recorded (mem_links.mpr ⟨j,(mem_inter.mp hj).2,hm⟩)
    rw [h.invisible d.toDesign he,hp e hr,slice,if_neg hn]
  have root : Represent (upper h.prune G.toEnds) T (charge h.prune G.toEnds p) :=
    ⟨p,fun e he => (h.collapse d.toDesign p hidden (sub he) (ext _ he)).symm⟩
  refine ((every r).add root).congr (fun e he => ?_)
  have h3 : charge h.prune G.toEnds p e + changes F G.toEnds U p e = charge F G.toEnds p e :=
    h.charge_parts _ _ e
  rw [pattern,h2,add_assoc,add_comm (changes ..),h3,h1 _ he]

theorem Prepared.critical (d : Prepared F G K R A) (hA : ∀ i ∈ A, i < 2*Q.n)
    (hE : ∀ e ∈ G.E, e < Q.m)
    (obs : Draw Q → Nodes × Nodes)
    (all : ∀ x, Snapshot F G K R A Q.n (sample x) (obs x).1 (obs x).2)
    (x : Draw Q) (fail : ¬Independent (upper (all x).keep.prune G.toEnds) (obs x).2) :
    ∃ i, Isolation.UniqueAt obs x i := by
  by_contra no
  have s := all x
  apply fail
  apply d.spanning hA s.keep s.sub s.ext
  apply Isolation.span (P:=fun r => Represent (upper s.keep.prune G.toEnds) (obs x).2
    (pattern F G.toEnds Q.n R A (obs x).1 r)) no
  · intro y hy
    have sy := all y
    rw [hy] at sy
    exact sy.rep d.toDesign
  · exact (Represent.zero _ _).congr fun _ _ => by simp [pattern,extraCost,changes,slice]
  · intro a b c ha hb hc k
    exact (ha.combine hb hc k).congr fun e _ => (pattern_comb ..).symm
  · intro a b ha he
    exact ha.congr fun e hm => pattern_same hA (hE e (s.sub hm)) he

theorem Prepared.rare {X : Type} (d : Prepared F G K R A) (hA : ∀ i ∈ A, i < 2*Q.n)
    (hE : ∀ e ∈ G.E, e < Q.m)
    (obs : Draw Q → Nodes × Nodes)
    (all : ∀ x, Snapshot F G K R A Q.n (sample x) (obs x).1 (obs x).2)
    (few : Isolation.Few (radius Q ^ 25) obs)
    (result : Draw Q → Option (ℕ × X))
    (failure : ∀ x, result x = none →
      ¬ Independent (upper (all x).keep.prune G.toEnds) (obs x).2) :
    (𝔼 x, (Schedule.missed Q (result x):ℝ)) ≤ 1 :=
  Isolation.rare few result (fun x hx => d.critical hA hE obs all x (failure x hx))

end
end GM
