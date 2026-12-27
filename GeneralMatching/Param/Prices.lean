import GeneralMatching.Param.Contact

/-!
補題 8 の輸送部分。元の輸送と残余グラフ上の輸送について、一回ずつ
整数の傾きで分ける。残余弧の向きに応じて傾きの符号を反転する。
-/
namespace GM.Param
open WM Directed
open WM.Flow (Changes)
noncomputable section

variable {T : Type} {S : Set T} {s : T → ℝ} {d : Changes} {q : ℕ}
  {l : T → Arcs} {x : T → Arc → ℕ} {p : T → Price} {k : T → Arc → ℤ}

theorem cross_residual (first : Project q d l x p k s S)
    (common : Common l x p k s S)
    (shape : ∀ u ∈ S, Shape q (l u))
    (np : ∀ u ∈ S, ∀ i < q, toLex (p u i) ≤ 0) :
    ∃ j : T → Arc → ℤ, (∀ u ∈ S, ∀ i ∈ residual q (l u) (x u), |j u i| ≤ 1) ∧
      ∀ u ∈ S, ∀ v ∈ S, Cross (residual q (l u) (x u)) (pin q (p v)) (j u) (s v-s u) := by
  classical
  have h (u) (hu : u ∈ S) (i) (hi : i ∈ residual q (l u) (x u)) :
      ∃ n : ℤ, |n| ≤ 1 ∧ ∀ v ∈ S,
        toLex (diff (pin q (p v)) i) ≤ toLex (wt i + rise n (s v-s u)) := by
    rcases mem_net.mp hi with ⟨e,he,rfl⟩|⟨e,he,ha,rfl⟩|⟨b,hb,rfl⟩
    · refine ⟨k u e,first.trend _ hu e he,fun v hv => ?_⟩
      have ht := (shape u hu).bounds e he
      change toLex (pin q (p v) (src e) - pin q (p v) (dst e)) ≤ toLex (wt e + _)
      rw [pin,pin,if_neg ht.2.1.ne,if_neg ht.2.2.1.ne]
      exact first.cross u hu v hv e he
    · refine ⟨-k u e,by rw [abs_neg]; exact first.trend _ hu _ he,fun v hv => ?_⟩
      have ht := (shape u hu).bounds e he
      have eq := common u hu v hv e he ((active_spec _ _ e he).mp ha)
      change toLex (pin q (p v) (dst e)-pin q (p v) (src e)) ≤ toLex (0 - wt e + _)
      rw [pin,pin,if_neg ht.2.2.1.ne,if_neg ht.2.1.ne,←neg_sub]
      unfold diff at eq
      rw [eq]
      apply le_of_eq
      apply congrArg toLex
      ext <;> simp [rise]
      ring
    · refine ⟨0,by simp,fun v hv => ?_⟩
      change toLex (pin q (p v) b-pin q (p v) q) ≤ toLex ((0:Weight) + _)
      simpa [pin,hb.ne,rise] using np v hv b hb
  choose! n hn using h
  exact ⟨n,fun u hu i hi => (hn _ hu _ hi).1,fun u hu v hv i hi => (hn _ hu _ hi).2 v hv⟩

def Responsive (q : ℕ) (d : Changes) (l : Arcs) (p : Price) : Prop :=
  Ready q d l ∧ ∃ x, Directed.Best d l x ∧ Canonical q l x p

theorem Responsive.witness {e : Arcs} {r : Price} (h : Responsive q d e r) :
    ∃ x, Path d e x r ∧ (∀ i ∈ e, x i ≤ q^2) ∧ Canonical q e x r ∧
      ∃ y, Path (supplies q) (residual q e x) y (pin q r) ∧
        ∀ i ∈ residual q e x, y i ≤ (room q)^2 := by
  obtain ⟨ready,z,best,can⟩ := h
  obtain ⟨x,opt,cap⟩ := bounded_best ready
  have tight := can.other best.bal opt
  have same : Canonical q e x r :=
    ⟨can.feasible,tight,can.nonpos,fun a ha ht hn => can.greatest _ ha
      (by
        have dual := (as_dual ha ht).common opt.bal best
        intro i hi ne
        have he := List.mem_toFinset.mpr hi
        exact Prod.ext (dual.first.eq i he ne)
          (dual.second.eq i (dual.first.support i he ne) ne)) hn⟩
  exact ⟨x,⟨opt.bal,tight⟩,cap,same,residual_path ready.toShape opt same⟩

def Varies (s : T → ℝ) (S : Set T) (l : T → Arcs) :=
  ∀ u ∈ S, ∀ i ∈ l u, ∃ n : ℤ, |n| ≤ 1 ∧ ∀ v ∈ S,
    ∃ j ∈ l v, src j = src i ∧ dst j = dst i ∧ wt j = wt i + rise n (s v - s u)

def PriceLinear (s : T → ℝ) (q : ℕ) (p : T → Price) (S : Set T) :=
  ∀ i < q, LinearOn s S (fun u => p u i)

theorem prices (h : ∀ u ∈ S, Responsive q d (l u) (p u)) (varies : Varies s S l) :
    Cover S (count q * count (room q)) (PriceLinear s q p) := by
  classical
  choose! x hx using fun u hu => (h u hu).witness
  choose! k hk using varies
  have shape u (hu : u ∈ S) := (h u hu).1.toShape
  have can u (hu : u ∈ S) := (hx u hu).2.2.1
  have first : Project q d l x p k s S := by
    refine ⟨fun _ hu => (hx _ hu).1,fun _ hu => (shape _ hu).count,fun _ hu =>
      (hx _ hu).2.1,fun _ hu _ hi => (hk _ hu _ hi).1,?_⟩
    intro u hu v hv i hi
    obtain ⟨j,hj,a,b,c⟩ := (hk _ hu _ hi).2 v hv
    have fe := (can v hv).feasible _ hj
    rw [a,b,c,←toLex_sub] at fe
    exact fe
  choose! y hy using fun u hu => (hx u hu).2.2.2
  let m u := residual q (l u) (x u)
  let r u := pin q (p u)
  apply first.cover.refine
  intro U su _ eq
  have part : Project q d l x p k s U :=
    ⟨fun i hi => first.localCost _ (su hi),fun i hi => first.small _ (su hi),
      fun i hi => first.cap _ (su hi),fun i hi => first.trend _ (su hi),
      fun i hi j hj => first.cross _ (su hi) _ (su hj)⟩
  obtain ⟨j,lim,cr⟩ := cross_residual part eq (fun i hi => shape _ (su hi))
    (fun i hi => (can _ (su hi)).nonpos)
  have second : Project (room q) (supplies q) m y r j s U := by
    exact ⟨fun _ hi => (hy _ (su hi)).1,
      fun _ hi => ((shape _ (su hi)).net_shape _).count,
      fun _ hi => (hy _ (su hi)).2,lim,cr⟩
  apply second.cover.implies
  intro V sv ne common i hi
  obtain ⟨u,hu⟩ := ne
  have all := propagate (second.localCost _ (sv hu)).bal
    (fun w => LinearOn s V (fun v => r v w)) (by
      simpa [r,pin] using (LinearOn.const s V (0:Weight))) (by
      intro e he nz next
      have hline := common.affine hu he nz
      apply (hline.add next).congr
      intro v _
      simp [diff])
  simpa [r,pin,hi.ne] using all i hi

end
end GM.Param
