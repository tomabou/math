import WLMI.Fallback.Route

/-! # Capped shortest labels and a total search -/
noncomputable section
namespace WLMI
open Function Finset
variable {K : Type} [Field K] {r n : ℕ}
  {S : Pair K r n} {w : Wt n} {p : Prices r} {d : Tree r n}
  {D F : Tab K r n} {l m : ℝ} {i j : Fin r} {e : Fin n} {z : Key}

theorem SearchOK.cap_nonneg (hs : SearchOK S w p d) (hv : Valid D F S) (hd : NonnegSlack S w p)
    (hedge : OpenEdge S w p d (z,j,i,e)) :
    (∀ a, 0 ≤ (d.1 a).getD z) ∧ (∀ b, (d.2.1 b).getD z ≤ z) := by
  obtain ⟨ha,hj,s,hi,hz⟩ := hedge
  change d.1 i = some s at hi
  change z = s + slack w p i j e at hz
  constructor
  · intro a
    cases h : d.1 a with
    | none => exact hz.symm ▸ add_nonneg (hs.nn _ _ hi) (hd ha).le
    | some t => exact hs.nn _ _ h
  · intro b
    cases h : d.2.1 b with
    | none => exact le_rfl
    | some t =>
      cases hf : S.2.2 b with
      | none => rw [hs.dst _ hf] at h; contradiction
      | some f =>
        obtain ⟨a,hf'⟩ := hv.back hf
        exact (hs.ahead i j e s a t ha hi hj ((hs.same a b f ⟨hf',hf⟩).trans h)).trans_eq hz.symm

theorem SearchOK.cap (hs : SearchOK S w p d) (hv : Valid D F S) (hd : Dual S w p l m)
    (hedge : OpenEdge S w p d (z,j,i,e)) :
    (∀ a, 0 ≤ (d.1 a).getD z) ∧ (∀ b, (d.2.1 b).getD z ≤ z) :=
  hs.cap_nonneg hv hd.nonnegSlack hedge

theorem SearchOK.lift_bound_nonneg (hs : SearchOK S w p d) (hv : Valid D F S) (hd : NonnegSlack S w p)
    (hc : Cheapest S w p d (z,j,i,e)) : Bounded S w (liftPrices p d z) := by
  intro a b f harc
  have hh : (d.2.1 b).getD z ≤ (d.1 a).getD z + slack w p a b f := by
    cases hd₁ : d.1 a with
    | none => exact ((hs.cap_nonneg hv hd (hc.mem)).2 b).trans (le_add_of_nonneg_right (hd harc).le)
    | some u =>
      cases hd₂ : d.2.1 b with
      | none => exact hc.lower harc hd₁ hd₂
      | some v => exact hs.closed _ _ _ _ _ harc hd₁ hd₂
  have he : (liftPrices p d z).1 a + (liftPrices p d z).2 b =
      bid (w f) + ((d.1 a).getD z + slack w p a b f - (d.2.1 b).getD z) := by
    dsimp [liftPrices,slack]
    abel
  rw [he]
  exact le_add_of_nonneg_right (sub_nonneg.mpr hh)

theorem SearchOK.lift_bound (hs : SearchOK S w p d) (hv : Valid D F S) (hd : Dual S w p l m)
    (hc : Cheapest S w p d (z,j,i,e)) : Bounded S w (liftPrices p d z) :=
  hs.lift_bound_nonneg hv hd.nonnegSlack hc

theorem SearchOK.dual (hs : SearchOK S w p d) (hv : Valid D F S) (hd : Dual S w p l m)
    (hc : Cheapest S w p d (z,j,i,e)) :
    Dual S w (realPrices (liftPrices p d z)) (l-real z) m := by
  obtain ⟨h₁,h₂⟩ := hs.cap hv hd (hc.mem)
  constructor
  · exact fun _ _ _ hh => (hs.lift_bound hv hd hc).weight hh
  · intro a b f hm
    have h := congrArg real (lift_matched (z := z) hs hm)
    simp only [real_add,real_price] at h
    exact (hd.tight _ _ _ hm).trans h.symm
  · constructor
    · intro a
      have h := real_mono (h₁ a)
      simp only [real_zero] at h
      simp only [realPrices,liftPrices,real_sub,real_add,real_price]
      linarith [hd.lx.1 a]
    · intro a ha
      simp [realPrices,liftPrices,hs.src _ ha,hd.lx.2 _ ha]
  · constructor
    · intro b
      simp only [realPrices,liftPrices,real_sub,real_add,real_price]
      linarith [real_mono (h₂ b), hd.ly.1 b]
    · intro b hb
      simp [realPrices,liftPrices,hs.dst _ hb,hd.ly.2 _ hb]

variable [DecidableEq K]

abbrev Plan (r n : ℕ) := Fin r × Prev r n × Prices r

def tick (S : Pair K r n) (w : Wt n) (p : Prices r) (d : Tree r n) :
    Tree r n ⊕ Option (Plan r n) :=
  match cheapest S w p d with
  | none => .inr none
  | some (t,b,a,f) =>
    match S.2.2 b with
    | none => .inr (some (b, (setB d b t a f).2.2, realPrices (liftPrices p d t)))
    | some g => match locate S.1.2 g with
      | none => .inr none
      | some u => .inl (extend d b t a f u)

def search (S : Pair K r n) (w : Wt n) (p : Prices r) : Option (Plan r n) :=
  (loop (tick S w p) (r+1) (initial S.1.2)).join

def Exit (D F : Tab K r n) (S : Pair K r n) (w : Wt n) : Option (Plan r n) → Prop
  | none => ∀ s, Common D F s → s.card ≤ (picked S.1.2).card
  | some (b,pr,p') => S.2.2 b = none ∧ ∃ q l' m' k,
    p' = realPrices q ∧ Dual S w p' l' m' ∧ Bounded S w q ∧
    k ≤ r+1 ∧ Trail S w q pr b k

theorem search_ok (hv : Valid D F S) (hd : Dual S w p l m) :
    Exit D F S w (search S w p) := by
  have step : ∀ d, SearchOK S w p d →
      (∀ d', tick S w p d = .inl d' → SearchOK S w p d' ∧ unseen d' < unseen d) ∧
      (∀ y, tick S w p d = .inr y → Exit D F S w y) := by
    intro d hs
    unfold tick
    cases hc : cheapest S w p d with
    | none =>
      refine ⟨by simp, ?_⟩
      intro y hy
      cases hy
      exact hs.cut hv hc
    | some v =>
      rcases v with ⟨t,b,a,f⟩
      dsimp only
      cases hb : S.2.2 b with
      | none =>
        refine ⟨by simp, ?_⟩
        intro y hy
        cases hy
        obtain ⟨k,hk,hr⟩ := hs.route hv (cheapest_mem hc) hb
        exact ⟨hb, _, _, _, k, rfl, hs.dual hv hd (optimal_edge hc), hs.lift_bound hv hd (optimal_edge hc), hk, hr⟩
      | some g =>
        obtain ⟨u,hu⟩ := hv.back hb
        simp only [locate_ok hv.ba hu]
        refine ⟨?_,by simp⟩
        intro d' h
        cases h
        exact ⟨hs.extend_ok hv hd (optimal_edge hc) ⟨hu,hb⟩, Nat.lt_of_succ_le
          (unseen_extend (cheapest_mem hc).2.1).le⟩
  obtain ⟨y,hy,hx⟩ := loop_total (P := SearchOK S w p) (m := unseen)
    (Q := Exit D F S w) (k := r+1) step (search_initial hd) (by simp [initial,unseen])
  rw [search,hy]
  exact hx

end WLMI
end

/-!
# Elementary elimination and tight pivots

Gaussian elimination is specified entry by entry. The two rows used by
one entering column can have different indices. Tightness implies both
pivot rows have minimum price on the support of the entering column.
-/
noncomputable section
namespace WLMI
open Finset Function
variable {K : Type} [Field K] {r n : ℕ} {D A : Tab K r n} {a : Lab r n}
  {i j u v : Fin r} {e f : Fin n}

def pivot (A : Tab K r n) (i : Fin r) (e : Fin n) : Tab K r n :=
  fun u f => if u = i then A i f / A i e else A u f - A u e * (A i f / A i e)

theorem pivot_one (h : A i e ≠ 0) (u : Fin r) :
    pivot A i e u e = if u = i then 1 else 0 := by
  simp [pivot, div_self h]

theorem pivot_old (hb : Basic A a) (hv : a v = some f) (hne : v ≠ i) (u : Fin r) :
    pivot A i e u f = if u = v then 1 else 0 := by
  by_cases hu : u = i
  · simp [pivot,hu,hb _ _ hv,Ne.symm hne]
  · simp [pivot,hu,hb _ _ hv,Ne.symm hne]

theorem Basic.pivot (hb : Basic A a) (h : A i e ≠ 0) :
    Basic (WLMI.pivot A i e) (update a i (some e)) := by
  intro v f hv
  by_cases he : v = i
  · subst v; rw [update_self] at hv; cases hv; exact pivot_one h
  · rw [update_of_ne he] at hv
    exact pivot_old hb hv he

theorem Basic.drop (hb : Basic A a) (i : Fin r) : Basic A (update a i none) := by
  intro v f hv
  by_cases he : v = i
  · subst v; simp at hv
  · rw [update_of_ne he] at hv; exact hb _ _ hv

theorem pivot_relation (h : A i e ≠ 0) {J : Type} [Fintype J] (g : J → Fin n) (c : J → K) :
    (∀ u, ∑ f, c f * A u (g f) = 0) ↔
    (∀ u, ∑ f, c f * pivot A i e u (g f) = 0) := by
  let y := fun u => ∑ f, c f * A u (g f)
  have eq (u : Fin r) : (∑ f, c f * pivot A i e u (g f)) =
      if u = i then y i / A i e else y u - A u e * (y i / A i e) := by
    by_cases hu : u = i
    · simp only [pivot,hu,ite_true,y,div_eq_mul_inv, sum_mul, mul_assoc]
    · simp only [pivot,hu,ite_false,y,div_eq_mul_inv,sum_mul,mul_sum,mul_sub,
        sum_sub_distrib]
      congr 1
      exact sum_congr rfl fun f _ => by ring
  simp only [eq]
  change (∀ u, y u = 0) ↔ _
  constructor
  · intro hy u; simp [hy]
  · intro hp u
    have hi : y i = 0 := by
      have h' := hp i
      simp [div_eq_zero_iff,h] at h'
      exact h'
    by_cases hu : u = i
    · exact hu ▸ hi
    · simpa [hu,hi] using hp u

theorem Represents.pivot (h : Represents D A) (he : A i e ≠ 0) :
    Represents D (WLMI.pivot A i e) := by
  intro J _ f c
  exact (h J f c).trans (pivot_relation he f c)

theorem pivot_fill (h : A u f = 0) (h' : pivot A i e u f ≠ 0) :
    A u e ≠ 0 ∧ A i f ≠ 0 := by
  by_cases hu : u = i
  · subst u; simp [pivot,h] at h'
  · simp [pivot,h,hu] at h'
    exact ⟨h'.1,h'.2.1⟩

theorem pivot_loss (he : A i e ≠ 0) (h : A u f ≠ 0) (h' : pivot A i e u f = 0) :
    A u e ≠ 0 ∧ A i f ≠ 0 := by
  by_cases hu : u = i
  · subst u; exact ⟨he,h⟩
  · constructor
    · intro hz; simp [pivot,hu,hz,h] at h'
    · intro hz; simp [pivot,hu,hz,h] at h'

variable {S : Pair K r n} {w : Wt n} {q : KP r} {b : Lab r n}

def change (S : Pair K r n) (i j : Fin r) (e : Fin n) (a b : Lab r n) : Pair K r n :=
  ((pivot S.1.1 i e, a), (pivot S.2.1 j e, b))

theorem Tight.left (ht : Tight S w q i j e) (hb : Bounded S w q) (h : S.1.1 u e ≠ 0) :
    q.1 i ≤ q.1 u := by
  have hl := hb u j e ⟨h,ht.1.2⟩
  rw [ht.2] at hl
  exact le_of_add_le_add_right hl

theorem Tight.right (ht : Tight S w q i j e) (hb : Bounded S w q) (h : S.2.1 v e ≠ 0) :
    q.2 j ≤ q.2 v := by
  have hl := hb i v e ⟨ht.1.1,h⟩
  rw [ht.2] at hl
  exact le_of_add_le_add_left hl

theorem Bounded.change (hb : Bounded S w q) (ht : Tight S w q i j e) (a b : Lab r n) :
    Bounded (WLMI.change S i j e a b) w q := by
  intro u v f harc
  have h₁ : ∃ u', S.1.1 u' f ≠ 0 ∧ q.1 u' ≤ q.1 u := by
    by_cases h : S.1.1 u f = 0
    · obtain ⟨h₁,h₂⟩ := pivot_fill h (i := i) (e := e) harc.1
      exact ⟨i,h₂,ht.left hb h₁⟩
    · exact ⟨u,h,le_rfl⟩
  have h₂ : ∃ v', S.2.1 v' f ≠ 0 ∧ q.2 v' ≤ q.2 v := by
    by_cases h : S.2.1 v f = 0
    · obtain ⟨h₁,h₂⟩ := pivot_fill h (i := j) (e := e) harc.2
      exact ⟨j,h₂,ht.right hb h₁⟩
    · exact ⟨v,h,le_rfl⟩
  obtain ⟨u',ha,hx⟩ := h₁
  obtain ⟨v',hb',hy⟩ := h₂
  exact (hb _ _ _ ⟨ha,hb'⟩).trans (add_le_add hx hy)

theorem Tight.survives (ht : Tight S w q i j e) (hb : Bounded S w q)
    (ht' : Tight S w q u v f) (hh : hops (q.2 j) < hops (q.2 v)) (a b : Lab r n) :
    Tight (change S i j e a b) w q u v f := by
  refine ⟨⟨?_,?_⟩,ht'.2⟩
  · intro hz
    obtain ⟨h₁,h₂⟩ := pivot_loss ht.1.1 ht'.1.1 hz
    have he := le_antisymm (ht.left hb h₁) (ht'.left hb h₂)
    have hc := congrArg hops he
    have := ht.hop
    have := ht'.hop
    omega
  · intro hz
    obtain ⟨h₁,h₂⟩ := pivot_loss ht.1.2 ht'.1.2 hz
    exact hh.ne (congrArg hops (le_antisymm (ht.right hb h₁) (ht'.right hb h₂)))

end WLMI
end

/-!
# Moving the free row along an augmenting path

During the reverse traversal, precisely one B slot is designated as the
hole. A slide removes the old mate of the entering A row and moves the
hole to that mate's B row. The final insertion uses a free A row.
-/
noncomputable section
namespace WLMI
open Finset Function
variable {K : Type} [Field K] {r n : ℕ}
  {A D F : Tab K r n} {a b : Lab r n} {S : Pair K r n} {w : Wt n}
  {i j u v : Fin r} {e f : Fin n} {q : KP r} {l m : ℝ} {pr : Prev r n}

theorem picked_fill (ha : a i = none) (e : Fin n) :
    picked (update a i (some e)) = insert e (picked a) := by
  ext g
  rw [mem_picked,mem_insert,mem_picked]
  constructor
  · rintro ⟨k,hk⟩
    by_cases he : k = i
    · left; subst k; simpa using hk.symm
    · right; exact ⟨k,by simpa [he] using hk⟩
  · rintro (rfl|⟨k,hk⟩)
    · exact ⟨i,update_self ..⟩
    · have he : k ≠ i := by rintro rfl; rw [ha] at hk; contradiction
      exact ⟨k,by simpa [he] using hk⟩

theorem Basic.picked_drop (hb : Basic A a) (hi : a i = some f) :
    picked (update a i none) = (picked a).erase f := by
  ext g
  rw [mem_picked,mem_erase,mem_picked]
  constructor
  · rintro ⟨k,hk⟩
    have he : k ≠ i := by rintro rfl; simp at hk
    rw [update_of_ne he] at hk
    exact ⟨fun h => he (hb.unique (h ▸ hk) hi),k,hk⟩
  · rintro ⟨hn,k,hk⟩
    have he : k ≠ i := by rintro rfl; exact hn (Option.some.inj (hk.symm.trans hi))
    exact ⟨k,by simpa [he] using hk⟩

theorem Basic.picked_replace (hb : Basic A a) (hi : a i = some f) (e : Fin n) :
    picked (update a i (some e)) = insert e ((picked a).erase f) := by
  rw [← hb.picked_drop hi, ← picked_fill (update_self i none a) e, update_idem]

def insertAt (S : Pair K r n) (i j : Fin r) (e : Fin n) : Pair K r n :=
  change S i j e (update S.1.2 i (some e)) (update S.2.2 j (some e))

def slide (S : Pair K r n) (i j : Fin r) (e : Fin n) (v : Fin r) : Pair K r n :=
  change S i j e (update S.1.2 i (some e)) (update (update S.2.2 v none) j (some e))

theorem Valid.fresh (hv : Valid D F S) (hj : S.2.2 j = none) (ha : Arc S i j e) :
    e ∉ picked S.1.2 := by
  rw [hv.same,mem_picked]
  rintro ⟨k,hk⟩
  have hn : j ≠ k := by rintro rfl; rw [hj] at hk; contradiction
  exact ha.2 (by simp [hv.bb k e hk,hn])

theorem Valid.insert (hv : Valid D F S) (hi : S.1.2 i = none) (hj : S.2.2 j = none)
    (ha : Arc S i j e) : Valid D F (insertAt S i j e) ∧
      (picked (insertAt S i j e).1.2).card = (picked S.1.2).card + 1 := by
  exact ⟨⟨hv.left.pivot ha.1,hv.right.pivot ha.2,hv.ba.pivot ha.1,hv.bb.pivot ha.2,
    by simp only [insertAt,change,picked_fill hi,picked_fill hj,hv.same]⟩,
    by simp only [insertAt,change,picked_fill hi, card_insert_of_notMem (hv.fresh hj ha)]⟩

theorem Valid.slide (hv : Valid D F S) (hm : Matched S i v f) (hj : S.2.2 j = none)
    (ha : Arc S i j e) : Valid D F (WLMI.slide S i j e v) ∧
      (picked (WLMI.slide S i j e v).1.2).card = (picked S.1.2).card := by
  have hn : j ≠ v := by rintro rfl; rw [hm.2] at hj; contradiction
  have hs : update S.2.2 v none j = none := by simp [hn,hj]
  have hf : f ∈ picked S.1.2 := mem_picked.mpr ⟨i,hm.1⟩
  have he : e ∉ (picked S.1.2).erase f := fun h => hv.fresh hj ha (mem_of_mem_erase h)
  exact ⟨⟨hv.left.pivot ha.1,hv.right.pivot ha.2,hv.ba.pivot ha.1,(hv.bb.drop v).pivot ha.2,
    by simp only [WLMI.slide,change,hv.ba.picked_replace hm.1,picked_fill hs,
      hv.bb.picked_drop hm.2,hv.same]⟩,
    by simp only [WLMI.slide,change,hv.ba.picked_replace hm.1,card_insert_of_notMem he,
      card_erase_add_one hf]⟩

/-- Floors at all free slots except the current hole. -/
structure Along (S : Pair K r n) (w : Wt n) (q : KP r) (l m : ℝ) (j : Fin r) : Prop where
  hole : S.2.2 j = none
  bd : Bounded S w q
  wt : ∀ a b g, Matched S a b g → w g = real (q.1 a) + real (q.2 b)
  low : FloorAt S.1.2 (realPrices q).1 l
  y : ∀ b, m ≤ real (q.2 b)
  other : ∀ b, b ≠ j → S.2.2 b = none → real (q.2 b) = m

theorem Along.exact_after (h : Along S w q l m j) (ht : Tight S w q i j e)
    (hv : Valid D F (change S i j e a b))
    (ha : a i = some e) (hb : b j = some e)
    (h₁ : ∀ u g, u ≠ i → a u = some g → S.1.2 u = some g)
    (h₂ : ∀ v g, v ≠ j → b v = some g → S.2.2 v = some g)
    (x y : Fin r) (g : Fin n) (hm : Matched (change S i j e a b) x y g) :
    w g = real (q.1 x) + real (q.2 y) := by
  by_cases he : g = e
  · subst g
    rw [hv.ba.unique hm.1 ha,hv.bb.unique hm.2 hb]
    exact ht.weight
  have hxi : x ≠ i := by rintro rfl; exact he (Option.some.inj (hm.1.symm.trans ha))
  have hyj : y ≠ j := by rintro rfl; exact he (Option.some.inj (hm.2.symm.trans hb))
  exact h.wt _ _ _ ⟨h₁ x g hxi hm.1,h₂ y g hyj hm.2⟩

theorem FloorAt.fill {x : Wt r} (hx : FloorAt a x l) (i : Fin r) (e : Fin n) :
    FloorAt (update a i (some e)) x l := by
  refine ⟨hx.1, fun k hk => ?_⟩
  by_cases h : k = i
  · simp [h] at hk
  · exact hx.2 k (by simpa [h] using hk)

theorem Along.finish (h : Along S w q l m j) (ht : Tight S w q i j e)
    (hv : Valid D F (insertAt S i j e)) : Dual (insertAt S i j e) w (realPrices q) l m := by
  refine ⟨fun _ _ _ ha => (h.bd.change ht _ _).weight ha, ?_, h.low.fill i e, h.y, ?_⟩
  · exact h.exact_after ht hv (update_self ..) (update_self ..)
      (fun u _ hn hu => by simpa [hn] using hu) (fun v _ hn hv => by simpa [hn] using hv)
  · intro v hv
    by_cases he : v = j
    · simp [insertAt,change,he] at hv
    · exact h.other _ he (by simpa [insertAt,change,he] using hv)

theorem Along.slide (h : Along S w q l m j) (ht : Tight S w q i j e)
    (hv : Valid D F (WLMI.slide S i j e v)) (hne : v ≠ j) :
    Along (WLMI.slide S i j e v) w q l m v := by
  refine ⟨by simp [WLMI.slide,change,hne], h.bd.change ht _ _, ?_, h.low.fill i e, h.y, ?_⟩
  · apply h.exact_after ht hv (update_self ..) (update_self ..)
    · intro u _ hn hu; simpa [hn] using hu
    · intro b _ hn hb
      by_cases he : b = v
      · simp [he,hne] at hb
      · simpa [hn,he] using hb
  · intro b hn hb
    by_cases he : b = j
    · simp [WLMI.slide,change,he] at hb
    · exact h.other b he (by simpa [WLMI.slide,change,he,hn] using hb)

end WLMI
end

/-! # Certified augmentation -/
noncomputable section
namespace WLMI
open Finset Function
variable {K : Type} [Field K] {r n : ℕ}
  {D F : Tab K r n} {S : Pair K r n} {w : Wt n} {p : Prices r}
  {i j u v : Fin r} {e f : Fin n} {q : KP r} {l m : ℝ} {pr : Prev r n} {k : ℕ}

/-- Lower parts of the saved path survive the two row operations and
the two changes of slot ownership. -/
theorem Trail.after (h : Trail S w q pr u k) (ht : Tight S w q i j e) (hb : Bounded S w q)
    (hj : hops (q.2 j) < hops (q.2 u)) (hv : hops (q.2 v) ≤ hops (q.2 u)) :
    Trail (slide S i j e v) w q pr u k := by
  induction h with
  | @last a b g hp hg ha =>
    have hai : a ≠ i := by
      intro he; subst a; have := ht.hop; have := hg.hop; omega
    exact .last hp (ht.survives hb hg hj _ _) (by simpa [slide,change,hai] using ha)
  | @more a b g c f k hp hg hm he _ ih =>
    have hai : a ≠ i := by
      intro eq; subst a; have := ht.hop; have := hg.hop; omega
    have hbc : hops (q.2 b) < hops (q.2 c) := by have := hg.hop; omega
    have hcj : c ≠ j := fun he => (hj.trans hbc).ne (congrArg (fun z => hops (q.2 z)) he.symm)
    have hcv : c ≠ v := fun he => (hv.trans_lt hbc).ne (congrArg (fun z => hops (q.2 z)) he.symm)
    exact .more hp (ht.survives hb hg hj _ _)
      ⟨by simpa [slide,change,hai] using hm.1, by simpa [slide,change,hcj,hcv] using hm.2⟩
      he (ih (hj.trans hbc) (hv.trans hbc.le))

def move (pr : Prev r n) (x : Pair K r n × Fin r) : (Pair K r n × Fin r) ⊕ Pair K r n :=
  let S := x.1
  let j := x.2
  match pr j with
  | none => .inr S
  | some (i,e) =>
    match S.1.2 i with
    | none => .inr (insertAt S i j e)
    | some f =>
      match locate S.2.2 f with
      | none => .inr S
      | some v => .inl (slide S i j e v,v)

theorem Trail.run (h : Trail S w q pr j k) (hv : Valid D F S) (ha : Along S w q l m j)
    {fuel : ℕ} (hfuel : k ≤ fuel) :
    ∃ S', loop (move pr) fuel (S,j) = some S' ∧ Valid D F S' ∧
      Dual S' w (realPrices q) l m ∧ (picked S'.1.2).card = (picked S.1.2).card + 1 := by
  induction fuel generalizing j S k with
  | zero => cases h <;> omega
  | succ fuel ih =>
    cases h with
    | @last i j e hp ht hi =>
      obtain ⟨hv',hc⟩ := hv.insert hi ha.hole ht.1
      exact ⟨_, by simp only [loop,move,hp,hi], hv',ha.finish ht hv',hc⟩
    | @more i j e v f k hp ht hm he htail =>
      have hjv : hops (q.2 j) < hops (q.2 v) := by have := ht.hop; omega
      have hne : v ≠ j := fun he => hjv.ne (congrArg (fun a => hops (q.2 a)) he.symm)
      obtain ⟨hv',hc⟩ := hv.slide hm ha.hole ht.1
      have ha' := ha.slide ht hv' hne
      have htail' := htail.after ht ha.bd hjv (v := v) le_rfl
      obtain ⟨S',hs',hv'',hd'',hc'⟩ := ih htail' hv' ha' (by omega)
      exact ⟨S',by simpa only [loop,move,hp,hm.1,locate_ok hv.bb hm.2] using hs',
        hv'',hd'',hc'.trans (congrArg (· + 1) hc)⟩

structure Good (D F : Tab K r n) (w : Wt n) (x : State K r n) : Prop where
  valid : Valid D F x.1
  dual : ∃ l m, Dual x.1 w x.2 l m

theorem Good.best {x : State K r n} (h : Good D F w x) :
    Best D F w (picked x.1.1.2) := by
  obtain ⟨l,m,hd⟩ := h.dual
  exact hd.best h.valid

def augment [DecidableEq K] (w : Wt n) (x : State K r n) : Option (State K r n) :=
  match search x.1 w x.2 with
  | none => none
  | some (j,pr,p') => (loop (move pr) (r+1) (x.1,j)).map (fun S' => (S',p'))

theorem Good.augment_ok [DecidableEq K] {x : State K r n} (h : Good D F w x) :
    match augment w x with
    | none => Largest D F w (picked x.1.1.2)
    | some y => Good D F w y ∧ (picked y.1.1.2).card = (picked x.1.1.2).card + 1 := by
  obtain ⟨l,m,hd⟩ := h.dual
  have hex := search_ok h.valid hd
  rw [augment]
  cases hs : search x.1 w x.2 with
  | none =>
    rw [hs] at hex
    exact ⟨h.best,hex⟩
  | some pl =>
    rcases pl with ⟨j,pr,p'⟩
    rw [hs] at hex
    obtain ⟨hj,q,l',m',k,hp,hd',hb,hk,ht⟩ := hex
    subst p'
    have ha : Along x.1 w q l' m' j :=
      ⟨hj,hb,hd'.tight,hd'.lx,hd'.ly.1,fun b _ => hd'.ly.2 b⟩
    obtain ⟨S',hs',hv',hd'',hc⟩ := ht.run h.valid ha hk
    simp only [hs', Option.map_some]
    exact ⟨⟨hv',l',m',hd''⟩,hc⟩

end WLMI
end
