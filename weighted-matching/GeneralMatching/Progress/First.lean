import GeneralMatching.Progress.Neighbors

/-! 補題 7 の第一の評価。すべての量を 2L 倍した自然数で扱う。 -/
namespace GM
open Finset Marks Move
noncomputable section

variable {F : Tree} {G : Network} {K : Cycles} {R H J N S U W T E : Nodes}
  {L : ℕ} {x f t t' : ℕ → ℕ} {c y b r : ℕ → Money} {i j u v e : ℕ} {m m' : Market}
  {g : Ends}

namespace Play
variable (h : Play F G K R N m c y L t b r x)
include h

theorem right_source :
    let B := m.D \ upSet F b
    let A := m.A ∩ still F G L b x
    2*L*B.card ≤ flow F G x (side F B) (side F (upSet F b)) + 2*L*A.card + 4*G.V.card := by
  intro B A
  have sb : B ⊆ F.R := sdiff_subset.trans h.stage.right
  have sa : A ⊆ F.R := inter_subset_left.trans h.stage.left
  have dp : Disjoint (upSet F b) A :=
    disjoint_left.mpr fun _ hp ha => (mem_still.mp (mem_inter.mp ha).2).2.1 hp
  have cap : ∀ i ∈ A, volume F G x i ≤ 2*L := by
    intro i hi
    obtain ⟨hr,_,hq⟩ := mem_still.mp (mem_inter.mp hi).2
    exact h.old_spare (mem_inter.mp hi).1 (h.quiet hr hq _ (F.self _ (F.roots hr)))
  have all : flow F G x (side F B) (side F (upSet F b) ∪ side F A) =
      load G.toEnds (outsideSet F G) x (side F B) := by
    apply traffic.all
    intro d hd hu hx
    have he := mem_darts.mp hd
    have a := G.toEnds.joins_dart d
    have iv := (a.both (h.ends (outside_sub _ _ he))).2
    have ub := side_top sb hu
    apply mem_union.mpr
    by_cases vp : F.top (G.head d) ∈ upSet F b
    · exact Or.inl (side_of iv vp)
    have ha := h.right_link he hx a ub vp
    refine Or.inr (side_of iv (mem_inter.mpr ⟨ha,mem_still.mpr ⟨Tree.index iv,vp,?_⟩⟩))
    intro hq
    obtain ⟨z,hz,eq,eq'⟩ := a.symm.dart
    have zmem : z ∈ darts (outsideSet F G) := mem_darts.mpr (hz.symm ▸ he)
    have hzpos : 0 < mass x z := by unfold mass; rw [hz]; exact hx
    have up := traffic.full (h.left_down ha hq) zmem (eq.symm ▸ Tree.located iv) hzpos
    rw [eq'] at up
    exact (mem_sdiff.mp ub).2 (side_top (up_sub ..) up)
  have cap' : flow F G x (side F A) (side F B) ≤ 2*L*A.card :=
    traffic.le.trans (load_bound sa cap)
  have low := h.demand sb
  rw [←all,flow_symm,flow_union _ _ _ _ (side_dis (up_sub ..) sa dp),flow_symm _ _ _ (side F (upSet F b))] at low
  exact low.trans (Nat.add_le_add_right (Nat.add_le_add_left cap' _) _)

theorem right_sink (a : Assign m.A m.D m.R f) :
    let P := upSet F b
    let Q := downSet F G L b x
    let B := m.D \ P
    let p := (vacant m.A m.D f ∩ P).card
    flow F G x (side F B) (side F P) ≤ 2*L*(p+(m.A ∩ P).card) ∧
    (m.D∩P).card ≤ (m.A∩Q).card+p := by
  intro P Q B p
  have ps : P ⊆ F.R := up_sub ..
  have qs : Q ⊆ F.R := down_sub ..
  have old := h.stage.pair a
  have bound (S W : Nodes) (sub : S ⊆ P)
      (cover : ∀ i ∈ S, ∀ j ∈ Q, i ≠ j → (upper F G.toEnds).adj R i j → j ∈ W) :
      S.card ≤ W.card + p := by
    have ct := old.neighbors (W:=W) (sub.trans ps) fun i hi j hj ne he =>
      cover i hi j (h.press h.sub (sub hi) hj ne he) ne he
    exact ct.trans (Nat.add_le_add_left (card_le_card (inter_subset_inter Subset.rfl sub)) _)
  refine ⟨?_,bound _ _ inter_subset_right ?_⟩
  · have ct : (P\m.A).card ≤ (Q\B).card+p := by
      apply bound _ _ sdiff_subset
      intro i hi j hj ne he
      exact mem_sdiff.mpr ⟨hj,fun hjb => (mem_sdiff.mp hi).2 (h.stage.touch _
        (mem_sdiff.mp hjb).1 _ he.symm ne.symm)⟩
    have need : P.card ≤ (Q\B).card + p + (m.A ∩ P).card := by
      rw [inter_comm,←card_sdiff_add_card_inter P m.A]
      exact Nat.add_le_add_right ct _
    have many : 2*L*(Q\B).card ≤ flow F G x (side F (Q\B)) (side F P) := by
      rw [flow_side (sdiff_subset.trans qs),
        show 2*L*(Q\B).card = ∑ _ ∈ Q\B, 2*L by simp [Nat.mul_comm]]
      exact sum_le_sum fun _ hi => (mem_downSet.mp (mem_sdiff.mp hi).1).2.2
    have dis : Disjoint (side F B) (side F (Q\B)) :=
      side_dis (sdiff_subset.trans h.stage.right) (sdiff_subset.trans qs) disjoint_sdiff
    have spent : flow F G x (side F B ∪ side F (Q\B)) (side F P) ≤ 2*L*P.card := by
      rw [flow_symm]
      apply le_trans traffic.le
      exact (Nat.le_add_left _ _).trans_eq (h.sent (J:=P) Subset.rfl)
    rw [flow_union _ _ _ _ dis] at spent
    have hn := Nat.mul_le_mul_left (2*L) need
    simp only [Nat.mul_add] at hn ⊢
    omega
  · intro i hi j hj ne he
    exact mem_inter.mpr ⟨h.stage.touch _ (mem_inter.mp hi).1 _ he ne,hj⟩

theorem first_estimate (a : Assign m.A m.D m.R f) :
    L*m.deficit ≤ 2*L*(vacant m.A m.D f ∩ upSet F b).card + 2*G.V.card := by
  let P := upSet F b
  let Q := downSet F G L b x
  let Z := still F G L b x
  have sep : Disjoint (m.A ∩ P) (m.A ∩ Q) := Disjoint.mono inter_subset_right
    inter_subset_right (class_dis ..)
  have eq : m.A \ ((m.A∩P) ∪ (m.A∩Q)) = m.A ∩ Z := by
    ext i
    simp only [mem_sdiff,mem_union,mem_inter,Z,mem_still,P,Q]
    have : i ∈ m.A → i ∈ F.R := fun hi => h.stage.left hi
    tauto
  have split := card_sdiff_add_card_eq_card
    (show (m.A ∩ P) ∪ (m.A ∩ Q) ⊆ m.A from union_subset inter_subset_left inter_subset_left)
  rw [eq,card_union_of_disjoint sep] at split
  have amount := Nat.mul_le_mul_left (2*L) (h.right_sink a).2
  have left := congrArg (fun i => 2*L*i) split
  have right := congrArg (fun i => 2*L*i) (card_sdiff_add_card_inter m.D P)
  have total := congrArg (fun i => 2*L*i) m.deficit_eq
  have low := h.right_source
  have high := (h.right_sink a).1
  simp only [P,Q,Z] at left right
  simp only [Nat.mul_add,Nat.mul_assoc] at left right total amount high low ⊢
  omega

theorem paid (f : ℕ → ℕ) :
    (vacant m.A m.D f ∩ upSet F b).card ≤ awards F N t b + (vacant m.A m.D f ∩ spots m t).card := by
  let B := vacant m.A m.D f ∩ upSet F b
  let W := B \ spots m t
  have sub : W ⊆ upSet F b := sdiff_subset.trans inter_subset_right
  have eq : ∑ i ∈ W, bonus F N t i = W.card := by
    calc
      _ = ∑ _ ∈ W, 1 := sum_congr rfl (fun i hi => h.stage.absent
        (mem_vacant.mp (mem_inter.mp (mem_sdiff.mp hi).1).1).1 (mem_sdiff.mp hi).2)
      _ = _ := by simp
  rw [←card_sdiff_add_card_inter B (spots m t),←eq]
  exact Nat.add_le_add (sum_le_sum_of_subset sub)
    (card_le_card (inter_subset_inter inter_subset_left Subset.rfl))

theorem gained {k : ℕ} (ac : k < 2*m.deficit) (big : 64*G.V.card ≤ L*k) :
    k < 8*awards F N t b := by
  obtain ⟨f,a,small⟩ := h.marks.sparse
  have fst := h.first_estimate a
  have paid := Nat.mul_le_mul_left L (h.paid f)
  have act := Nat.mul_lt_mul_of_pos_left ac h.width
  have perm (n) : L * (2*n) = 2*(L*n) := by ring
  rw [perm] at act
  rw [Nat.mul_add] at paid
  rw [Nat.mul_assoc] at fst
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le L)
  rw [Nat.mul_left_comm]
  omega

end Play
end
end GM
