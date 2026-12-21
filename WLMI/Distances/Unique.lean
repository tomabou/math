import WLMI.Scaling.LayerAdjust

/-! # Uniqueness of truncated distances, regardless of tie-breaking -/
noncomputable section
namespace WLMI
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {w : Wt n} {p : Prices r} {d d' : Tree r n} {i j u v : Fin r} {e f : Fin n}
  {t s a b : Key}

structure SinkPath (S : Pair K r n) (w : Wt n) (p : Prices r) (d : Tree r n) (t : Key) : Prop where
  hs : SearchOK S w p d
  openAt : ∃ i j e, Cheapest S w p d (t,j,i,e) ∧ S.2.2 j = none

theorem SinkPath.bound (h : SinkPath S w p d t) (hv : Valid D F S) (hn : NonnegSlack S w p)
    (ha : Arc S i j e) : (d.2.1 j).getD t ≤ (d.1 i).getD t + slack w p i j e := by
  obtain ⟨_,_,_,hc,_⟩ := h.openAt
  cases hd₁ : d.1 i with
  | none => exact ((h.hs.cap_nonneg hv hn hc.mem).2 j).trans (le_add_of_nonneg_right (hn ha).le)
  | some u =>
    cases hd₂ : d.2.1 j with
    | none => exact hc.lower ha hd₁ hd₂
    | some v => exact h.hs.closed _ _ _ _ _ ha hd₁ hd₂

theorem SinkPath.via (h : SinkPath S w p d t) (hv : Valid D F S) (hn : NonnegSlack S w p)
    (hs : SearchOK S w p d') (hi : d'.1 i = some s) : (d.1 i).getD t ≤ s := by
  suffices ∀ k : ℕ, ∀ i s, d'.1 i = some s → hops s ≤ k → (d.1 i).getD t ≤ s from
    this (hops s).toNat i s hi (Int.self_le_toNat _)
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i a ht hk
    cases hi' : S.1.2 i with
    | none =>
      have he := Option.some.inj (ht.symm.trans (hs.src i hi'))
      simp [h.hs.src i hi',he]
    | some f =>
      obtain ⟨j,hj⟩ := hv.mate hi'
      obtain ⟨u,e,s,_,hu,ha,he⟩ :=
        hs.path _ _ ((hs.same i j f ⟨hi',hj⟩).symm.trans ht)
      have h₁ : hops a = hops s + 1 := by rw [he]; simp [slack]
      have h₂ := (hs.ht _ _ hu).1
      rw [he,h.hs.same i j f ⟨hi',hj⟩]
      apply (h.bound hv hn ha).trans
      gcongr
      exact ih (hops s).toNat (by omega) u s hu (Int.self_le_toNat _)

theorem SinkPath.le (h : SinkPath S w p d t) (hv : Valid D F S) (hn : NonnegSlack S w p)
    (h' : SinkPath S w p d' s) : t ≤ s := by
  obtain ⟨i,j,e,hc,hj⟩ := h'.openAt
  obtain ⟨ha,_,b,hb,he⟩ := hc.mem
  change s = b + slack w p i j e at he
  change d'.1 i = some b at hb
  change Arc S i j e at ha
  have hh := h.bound hv hn ha
  rw [h.hs.dst j hj,Option.getD_none] at hh
  rw [he]
  apply hh.trans
  gcongr
  exact h.via hv hn h'.hs hb

theorem SinkPath.left (h : SinkPath S w p d t) (hv : Valid D F S) (hn : NonnegSlack S w p)
    (h' : SinkPath S w p d' s) (i : Fin r) : (d.1 i).getD t ≤ (d'.1 i).getD s := by
  cases hi : d'.1 i with
  | some a => exact h.via hv hn h'.hs hi
  | none =>
    obtain ⟨u,v,e,hc,_⟩ := h.openAt
    have ht := h.le hv hn h'
    cases h₁ : d.1 i with
    | none => exact ht
    | some a =>
      obtain ⟨ha,hj,b,hb,he⟩ := hc.mem
      exact (h.hs.ahead u v e b i a ha hb hj h₁).trans ((le_of_eq he.symm).trans ht)

theorem SinkPath.unique (h : SinkPath S w p d t) (hv : Valid D F S) (hn : NonnegSlack S w p)
    (h' : SinkPath S w p d' s) : liftPrices p d t = liftPrices p d' s := by
  have ht := le_antisymm (h.le hv hn h') (h'.le hv hn h)
  subst s
  have he (i : Fin r) := le_antisymm (h.left hv hn h' i) (h'.left hv hn h i)
  have hf (j : Fin r) : (d.2.1 j).getD t = (d'.2.1 j).getD t := by
    cases hj : S.2.2 j with
    | none => rw [h.hs.dst j hj,h'.hs.dst j hj]
    | some f =>
      obtain ⟨i,hi⟩ := hv.back hj
      rw [← h.hs.same i j f ⟨hi,hj⟩,← h'.hs.same i j f ⟨hi,hj⟩,he]
  simp only [liftPrices,he,hf]

variable [DecidableEq K] {k l : ℕ} (H : Fast.TreeCost K (Fin r) r k l)

theorem SinkPath.adjust (h : SinkPath S (Layer.gaps w) p d t) (hv : Valid D F S)
    (hn : NonnegSlack S (Layer.gaps w) p) :
    Layer.adjust H S w p.1 p.2 = realPrices (liftPrices p d t) := by
  let w' := Layer.gaps w
  let Q (u : Cert.Response r n) : Prop := match u with
    | .inl _ => False
    | .inr pl => pl.2.2 = realPrices (liftPrices p d t)
  have step : ∀ z, Fast.Invariant H S w' p z →
      (∀ z', Fast.update H S w' p z = .inl z' →
        Fast.Invariant H S w' p z' ∧ unseen z'.1 < unseen z.1) ∧
      (∀ u, Fast.update H S w' p z = .inr u → Q u) := by
    rintro ⟨d',c⟩ ⟨hs,ha⟩
    dsimp only at hs ha ⊢
    unfold Fast.update
    dsimp only
    cases ho : Fast.pick H w' c with
    | none =>
      exfalso
      obtain ⟨i,j,e,hc,hj⟩ := h.openAt
      have hb : ∀ i s, d.1 i = some s → ∃ a, d'.1 i = some a := by
        suffices ∀ k : ℕ, ∀ i s, d.1 i = some s → hops s ≤ k → ∃ a, d'.1 i = some a from
          fun i s hi => this (hops s).toNat i s hi (Int.self_le_toNat _)
        intro k
        induction k using Nat.strong_induction_on with
        | h k ih =>
          intro i a ht hk
          cases hi' : S.1.2 i with
          | none => exact ⟨0,hs.src i hi'⟩
          | some f =>
            obtain ⟨j,hj⟩ := hv.mate hi'
            obtain ⟨u,e,s,_,hu,hg,he⟩ :=
              h.hs.path _ _ ((h.hs.same i j f ⟨hi',hj⟩).symm.trans ht)
            have h₁ : hops a = hops s + 1 := by rw [he]; simp [slack]
            have h₂ := (h.hs.ht _ _ hu).1
            obtain ⟨b,hm⟩ := ih (hops s).toNat (by omega) u s hu (Int.self_le_toNat _)
            rw [hs.same i j f ⟨hi',hj⟩]
            cases hm' : d'.2.1 j with
            | some a => exact ⟨a,rfl⟩
            | none =>
              obtain ⟨_,he',_⟩ := cheapest_le (w := w') (p := p) hg hm hm'
              rw [ha.empty ho] at he'; contradiction
      obtain ⟨hg,_,s,hb',_⟩ := hc.mem
      obtain ⟨a,hm⟩ := hb i s hb'
      obtain ⟨_,he',_⟩ := cheapest_le (w := w') (p := p) hg hm (hs.dst j hj)
      rw [ha.empty ho] at he'; contradiction
    | some u =>
      rcases u with ⟨s,b,i,f⟩
      have hc := ha.chosen ho
      unfold Fast.hit
      dsimp only
      cases hb : S.2.2 b with
      | none =>
        refine ⟨by simp,?_⟩
        intro u hu; cases hu
        exact congrArg realPrices (h.unique hv hn ⟨hs,i,b,f,hc,hb⟩).symm
      | some g =>
        obtain ⟨u,hu⟩ := hv.back hb
        simp only [locate_ok hv.ba hu,Option.getD_some]
        refine ⟨?_,by simp⟩
        intro z' hz; cases hz
        have he : d'.1 u = none := (hs.same u b g ⟨hu,hb⟩).trans hc.mem.2.1
        exact ⟨⟨hs.extend_nonneg hv hn hc ⟨hu,hb⟩,ha.revised he⟩,
          Nat.lt_of_succ_le (unseen_extend hc.mem.2.1).le⟩
  obtain ⟨u,hu,hu'⟩ := loop_total (P := Fast.Invariant H S w' p) (m := fun z => unseen z.1)
    (Q := Q) (k := r+1) (x := Fast.start H S p) step
      ⟨initial_of_nonneg hn,Fast.prepared H _ _ _⟩ (by simp [Fast.start,initial,unseen])
  change (match Fast.search H S w' p with
    | .inl _ => p
    | .inr pl => pl.2.2) = _
  rw [Fast.search,hu]
  cases u with
  | inl _ => exact False.elim hu'
  | inr _ => exact hu'

end WLMI
