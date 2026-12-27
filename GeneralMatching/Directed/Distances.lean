import GeneralMatching.Directed.Residual

/-! 終点への一斉輸送。正流量の弧による閉包は全ての点を覆う。 -/
namespace GM.Directed
open WM Finset
open WM.Flow (Changes)
open FlowLP (cost grad)
noncomputable section

variable {q : ℕ} {d : Changes} {l : Arcs} {e : Arc} {x y : Arc → ℕ}
  {p : Price} {use : Arc → Bool}

def ExtraOf (l : Arcs) (x : Arc → ℕ) (use : Arc → Bool) :=
  ∀ i ∈ l, use i = true ↔ x i ≠ 0

def extend (q : ℕ) (p : Price) (v : ℕ) : Weight :=
  if v = q then ((∑ i ∈ range q, |(p i).1|) + 1,0) else p v

theorem extend_old (p : Price) {v : ℕ} (hv : v < q) : extend q p v = p v := if_neg hv.ne

theorem extend_big (p : Price) {v : ℕ} (hv : v < q) :
    toLex (p v) - toLex (extend q p q) ≤ 0 := by
  have hh := single_le_sum (f:=fun i => |(p i).1|) (fun i _ => abs_nonneg _) (mem_range.mpr hv)
  apply sub_nonpos.mpr
  apply Prod.Lex.le_iff.mpr
  left
  change (p v).1 < (extend q p q).1
  rw [extend,if_pos rfl]
  exact (le_abs_self _).trans_lt (lt_add_of_le_of_pos hh zero_lt_one)

theorem Shape.extended (h : Shape q l) (hp : Feasible l p) (tight : TightOn l x p)
    (used : ExtraOf l x use) : Feasible (net q l use) (extend q p) := by
  intro i hi'
  rcases mem_net.mp hi' with ⟨i,hi,rfl⟩|⟨i,hi,hu,rfl⟩|⟨v,hv,rfl⟩
  · change toLex (extend q p (src i)) - toLex (extend q p (dst i)) ≤ toLex (wt i)
    rw [extend_old p (h.bounds _ hi).2.1,extend_old p (h.bounds _ hi).2.2.1]
    exact hp i hi
  · change toLex (extend q p (dst i)) - toLex (extend q p (src i)) ≤ toLex (0-wt i)
    rw [extend_old p (h.bounds _ hi).2.1,extend_old p (h.bounds _ hi).2.2.1,
      ← tight i hi ((used i hi).mp hu),zero_sub,neg_sub,toLex_sub]
  · change toLex (extend q p v) - toLex (extend q p q) ≤ 0
    rw [extend_old p hv]
    exact extend_big p hv

theorem feasible_extra (h : Shape q l) (use : Arc → Bool) :
    ∃ y, Bal (supplies q) (net q l use) y := by
  let y (e : Arc) : ℕ := if dst e = q then 1 else 0
  refine ⟨y,fun z => ?_⟩
  rw [cost,shape_split h,supply_sum]
  have hf : ∀ i ∈ l.toFinset, y (fwd i) = 0 := fun i hi =>
    if_neg (h.original (List.mem_toFinset.mp hi)).1.ne
  have hr : ∀ i ∈ (l.filter use).toFinset, y (rev i) = 0 := fun i hi =>
    if_neg (h.original (List.mem_filter.mp (List.mem_toFinset.mp hi)).1).2.ne
  rw [sum_eq_zero (s:=l.toFinset) (by intro i hi; simp [hf i hi]),
    sum_eq_zero (s:=(l.filter use).toFinset) (by intro i hi; simp [hr i hi]),zero_add,zero_add]
  exact sum_congr rfl fun i _ => by simp [y,exitArc,grad,src,dst]

theorem distance_ready (h : Shape q l) (opt : Best d l x) (used : ExtraOf l x use) :
    Ready (room q) (supplies q) (net q l use) := by
  obtain ⟨p,hp,ht⟩ := price_exists opt
  refine ⟨h.net_shape use,Nat.succ_pos _,?_,?_,feasible_extra h use,?_,
    _,_,as_prices (h.extended hp ht used)⟩
  · intro a ha
    unfold room
    rcases List.mem_append.mp ha with hm|hm
    · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hm
      have := List.mem_range.mp hv
      change v < _
      omega
    · obtain rfl := List.mem_singleton.mp hm
      change q < _
      omega
  · simp [supplies,room]; omega
  · intro z hz
    rw [supply_sum]
    have le : ∑ i ∈ range q, (z i - z q) ≤ (q:ℝ) := by
      have local_bound (i : ℕ) : z i - z q ≤ 1 := by
        rcases hz i with a|a <;> rcases hz q with b|b <;> linarith
      simpa using sum_le_sum (s:=range q) (fun i _ => local_bound i)
    apply le.trans
    exact_mod_cast (show q ≤ (room q)^2 from
      (show q ≤ room q by unfold room; omega).trans (Nat.le_self_pow (by decide) _))

theorem propagate (bal : Bal (supplies q) l y) (C : ℕ → Prop) (root : C q)
    (step : ∀ i ∈ l, y i ≠ 0 → C (dst i) → C (src i)) : ∀ v < q, C v := by
  classical
  let z (v : ℕ) : ℝ := if C v then 0 else 1
  have zero : z q = 0 := if_pos root
  have le : cost l.toFinset y (grad src dst z) ≤ 0 := by
    apply sum_nonpos
    intro i hi
    by_cases h : y i = 0
    · simp [h]
    refine mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr ?_)
    have imp := step i (List.mem_toFinset.mp hi) h
    unfold z
    split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto
  rw [bal,supply_sum] at le
  intro v hv
  by_contra hn
  have pos (i : ℕ) (_ : i ∈ range q) : 0 ≤ z i - z q := by
    rw [zero,sub_zero]; unfold z; split <;> norm_num
  have bad := (single_le_sum pos (mem_range.mpr hv)).trans le
  rw [zero,sub_zero,show z v = 1 from if_neg hn] at bad
  exact one_pos.not_ge bad

def normal (p : Price) (q v : ℕ) : Weight := p v - p q

theorem normal_sub (p : Price) (q u v : ℕ) : normal p q u - normal p q v = p u - p v := by
  unfold normal
  abel

theorem canonical (h : Shape q l) (used : ExtraOf l x use) (bal : Bal (supplies q) (net q l use) y)
    (feas : Feasible (net q l use) p) (tight : TightOn (net q l use) y p) :
    Canonical q l x (normal p q) := by
  have fwd_le (i : Arc) (hi : i ∈ l) :
      toLex (p (src i)) - toLex (p (dst i)) ≤ toLex (wt i) :=
    feas (fwd i) (mem_net.mpr (.inl ⟨_,hi,rfl⟩))
  refine ⟨?_,?_,?_,?_⟩
  · intro i hi
    rw [← toLex_sub,normal_sub,toLex_sub]
    exact fwd_le i hi
  · intro i hi hu
    have rev_le : toLex (p (dst i)) - toLex (p (src i)) ≤ toLex (0-wt i) :=
      feas (rev i) (mem_net.mpr (.inr (.inl ⟨_,hi,(used _ hi).mpr hu,rfl⟩)))
    rw [zero_sub,toLex_neg] at rev_le
    rw [normal_sub]
    apply toLex.injective
    rw [toLex_sub]
    exact le_antisymm (fwd_le i hi) (by simpa using neg_le_neg rev_le)
  · intro v hv
    rw [normal,toLex_sub]
    exact feas (exitArc q v) (mem_net.mpr (.inr (.inr ⟨_,hv,rfl⟩)))
  · intro r hr ht hn
    let C (v : ℕ) := v = q ∨ toLex (r v) ≤ toLex (normal p q v)
    have step : ∀ i ∈ net q l use, y i ≠ 0 → C (dst i) → C (src i) := by
      intro i hi hy cont
      have eq := tight i hi hy
      rcases mem_net.mp hi with ⟨e,he,rfl⟩|⟨e,he,hu,rfl⟩|⟨v,hv,rfl⟩
      · right
        have prev : toLex (r (dst e)) ≤ toLex (normal p q (dst e)) :=
          cont.resolve_left (h.bounds e he).2.2.1.ne
        have le := hr e he
        change p (src e) - p (dst e) = wt e at eq
        rw [← eq,← normal_sub p q,toLex_sub] at le
        exact (sub_le_sub_iff_right _).mp (le.trans (sub_le_sub_left prev _))
      · right
        have prev : toLex (r (src e)) ≤ toLex (normal p q (src e)) :=
          cont.resolve_left (h.bounds e he).2.1.ne
        change p (dst e) - p (src e) = 0 - wt e at eq
        rw [← ht e he ((used e he).mp hu),zero_sub,neg_sub] at eq
        rw [← normal_sub p q] at eq
        have le := congrArg toLex eq
        simp only [toLex_sub] at le
        exact (sub_le_sub_iff_right _).mp (le.ge.trans (sub_le_sub_left prev _))
      · right
        change p v - p q = (0:Weight) at eq
        exact (hn v hv).trans_eq (congrArg toLex eq.symm)
    intro v hv
    exact (propagate bal C (.inl rfl) step v hv).resolve_left hv.ne

end
end GM.Directed
