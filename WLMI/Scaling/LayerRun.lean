import WLMI.Distances.Refresh

/-!
# Integer-weight refinement, local price and order conditions

During a phase the two column prices p, q are fixed, with w = p + q + 1.
A tight row-column-row path strictly decreases its numerical ranks.
Rank zero retires the label and the top rank retires the two new matched
rows, which cannot receive a tight edge. A failed search changes ranks
alone. Private columns are represented by empty slots.
-/
noncomputable section
namespace WLMI.Layer
open Function
abbrev Height (n : ℕ) := Fin n → ℕ
abbrev Order (r n : ℕ) := Height r × Height r × Height n
abbrev Frame (K : Type) (r n : ℕ) := Pair K r n × Prices r × Order r n

variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
 {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
 {i j u v : Fin r} {e f : Fin n} {T : ℕ}

def Left (S : Pair K r n) (x : Wt r) (p : Wt n) (i : Fin r) (e : Fin n) :=
  S.1.1 i e ≠ 0 ∧ x i = p e

def Right (S : Pair K r n) (y : Wt r) (q : Wt n) (j : Fin r) (e : Fin n) :=
  S.2.1 j e ≠ 0 ∧ y j = q e

structure Good (S : Pair K r n) (x y : Wt r) (a b : Height r) (c : Height n)
    (p q : Wt n) (T : ℕ) : Prop where
  l : ∀ {i e}, S.1.1 i e ≠ 0 → p e ≤ x i
  r : ∀ {j e}, S.2.1 j e ≠ 0 → q e ≤ y j
  lt : ∀ {i e}, Left S x p i e → c e < a i
  rt : ∀ {j e}, Right S y q j e → b j < c e
  pos : ∀ i, 0 < a i
  cap : ∀ e, c e < T
  pair : ∀ {i j e}, Matched S i j e →
    x i = p e ∧ y j = q e + 1 ∧ a i = b j ∧ c e = 0

structure BestArc (S : Pair K r n) (x y : Wt r) (b : Height r) (c : Height n)
    (p q : Wt n) (i j : Fin r) (e : Fin n) : Prop where
  left : Left S x p i e
  right : Right S y q j e
  high : ∀ {f}, Left S x p i f → c f ≤ c e
  low : ∀ {v}, Right S y q v e → b v ≤ b j

theorem BestArc.arc (h : BestArc S x y b c p q i j e) : Arc S i j e :=
  ⟨h.left.1,h.right.1⟩

theorem Good.chain (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e) :
    b j < c e ∧ c e < a i := ⟨h.rt z.right,h.lt z.left⟩

def boost (y : Wt r) (j : Fin r) := update y j (y j + 1)

theorem boost_le (y : Wt r) (j v : Fin r) : y v ≤ boost y j v := by
  by_cases he : v = j <;> simp [boost, he]

variable {a' b' : Lab r n}

theorem Good.afterL (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e)
    (hu : (change S i j e a' b').1.1 u f ≠ 0) :
    p f ≤ x u ∧ (x u = p f → c f < a u ∨ u = i) ∧
    (x u = p f → c f ≤ c e ∨ Left S x p u f) := by
  by_cases he : S.1.1 u f = 0
  · obtain ⟨hl,hr⟩ := pivot_fill he hu
    have hm := h.l hl
    have hn := h.l hr
    have hi := z.left.2
    refine ⟨by linarith,?_⟩
    have hg (he : x u = p f) : c f ≤ c e ∧ c e < a u :=
      ⟨z.high ⟨hr,by linarith⟩,h.lt ⟨hl,by linarith⟩⟩
    exact ⟨fun he => .inl ((hg he).1.trans_lt (hg he).2),fun he => .inl (hg he).1⟩
  exact ⟨h.l he,fun hx => .inl (h.lt ⟨he,hx⟩),fun hx => .inr ⟨he,hx⟩⟩

theorem Good.afterR (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e)
    (hv : (change S i j e a' b').2.1 v f ≠ 0) :
    q f ≤ boost y j v ∧ (boost y j v = q f →
      v ≠ j ∧ f ≠ e ∧ b v < c f ∧ (b v ≤ b j ∨ Right S y q v f)) := by
  have hj := z.right.2
  have ha : q f ≤ y v ∧ (y v = q f → b v < c f ∧ (b v ≤ b j ∨ Right S y q v f)) := by
    by_cases he : S.2.1 v f = 0
    · obtain ⟨hl,hr⟩ := pivot_fill he hv
      have hm := h.r hl
      have hn := h.r hr
      refine ⟨by linarith,fun he => ?_⟩
      have h₁ := z.low (v := v) ⟨hl,by linarith⟩
      have h₂ := h.rt (j := j) (e := f) ⟨hr,by linarith⟩
      exact ⟨h₁.trans_lt h₂,.inl h₁⟩
    exact ⟨h.r he,fun hy => ⟨h.rt ⟨he,hy⟩,.inr ⟨he,hy⟩⟩⟩
  refine ⟨ha.1.trans (boost_le _ _ _),fun hy => ?_⟩
  have hne : v ≠ j := by
    rintro rfl
    simp [boost] at hy
    linarith [ha.1]
  have hfe : f ≠ e := by
    rintro rfl
    exact hv (by simp [change,pivot_one z.right.1,hne])
  exact ⟨hne,hfe,ha.2 (by simpa [boost,hne] using hy)⟩

end WLMI.Layer
end

/-! # Price and priority preservation along an admissible path -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

variable {a' b' : Lab r n}

theorem Good.change_ok (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e)
    (hv : Valid D F (change S i j e a' b'))
    (ha : a' i = some e) (hb : b' j = some e)
    (h₁ : ∀ u g, u ≠ i → a' u = some g → S.1.2 u = some g)
    (h₂ : ∀ v g, v ≠ j → b' v = some g → S.2.2 v = some g) :
    Good (change S i j e a' b') x (boost y j) (update a i T) (update b j T)
      (update c e 0) p q T := by
  have hp : 0 < T := Nat.zero_lt_of_lt (h.cap e)
  constructor
  · exact fun hu => (h.afterL z hu).1
  · exact fun hu => (h.afterR z hu).1
  · intro u f hu
    have hle : update c e 0 f ≤ c f := by by_cases hf : f = e <;> simp [hf]
    by_cases he : u = i
    · rw [he,update_self]; exact hle.trans_lt (h.cap _)
    · rw [update_of_ne he]; exact hle.trans_lt (((h.afterL z hu.1).2.1 hu.2).resolve_right he)
  · intro v f hv'
    obtain ⟨hn,hf,hv'',_⟩ := (h.afterR z hv'.1).2 hv'.2
    simpa [hf,hn] using hv''
  · intro u; by_cases he : u = i <;> simp [he,hp,h.pos]
  · intro f; by_cases he : f = e <;> simp [he,hp,h.cap]
  · intro u v f hm
    by_cases he : f = e
    · subst f
      rw [hv.ba.unique hm.1 ha,hv.bb.unique hm.2 hb]
      simp [boost,z.left.2,z.right.2]
    have hui : u ≠ i := by rintro rfl; exact he (Option.some.inj (hm.1.symm.trans ha))
    have hvj : v ≠ j := by rintro rfl; exact he (Option.some.inj (hm.2.symm.trans hb))
    simpa [boost,hui,hvj,he] using h.pair (i := u) (j := v) (e := f)
      ⟨h₁ _ _ hui hm.1,h₂ _ _ hvj hm.2⟩

theorem Good.insert (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e)
    (hv : Valid D F (insertAt S i j e)) :
    Good (insertAt S i j e) x (boost y j) (update a i T) (update b j T)
      (update c e 0) p q T :=
  h.change_ok z hv (update_self ..) (update_self ..)
    (fun _ _ hn hu => by simpa [hn] using hu) (fun _ _ hn hu => by simpa [hn] using hu)

theorem Good.slide (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e)
    (hv : Valid D F (WLMI.slide S i j e v)) :
    Good (WLMI.slide S i j e v) x (boost y j) (update a i T) (update b j T)
      (update c e 0) p q T := by
  apply h.change_ok z hv (update_self ..) (update_self ..)
    (fun _ _ hn hu => by simpa [hn] using hu)
  intro k g hk hg
  by_cases hkv : k = v
  · rw [update_of_ne hk, hkv,update_self] at hg; contradiction
  · simpa [hk,hkv] using hg

theorem BestArc.preserve (g : BestArc S x y b c p q u v f)
    (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e)
    (hh : a i ≤ b v) (a' b' : Lab r n) :
    BestArc (change S i j e a' b') x (boost y j) (update b j T)
      (update c e 0) p q u v f := by
  obtain ⟨hj,hi⟩ := h.chain z
  obtain ⟨hv,hu⟩ := h.chain g
  have hfe : f ≠ e := by rintro rfl; omega
  have hvj : v ≠ j := by rintro rfl; omega
  have ht := z.left.2
  have ht' := z.right.2
  have hg := g.left.2
  have hg' := g.right.2
  constructor
  · refine ⟨fun hz => ?_,hg⟩
    obtain ⟨hl,hr⟩ := pivot_loss z.left.1 g.left.1 hz
    have := h.l hl
    have := h.l hr
    have := h.lt (i := i) (e := f) ⟨hr,by linarith⟩
    omega
  · refine ⟨fun hz => ?_,by simpa [boost,hvj] using hg'⟩
    obtain ⟨hl,hr⟩ := pivot_loss z.right.1 g.right.1 hz
    have := h.r hl
    have := h.r hr
    have := h.rt (j := v) (e := e) ⟨hl,by linarith⟩
    omega
  · intro k hk
    rw [update_of_ne hfe]
    have hle : update c e 0 k ≤ c k := by by_cases he : k = e <;> simp [he]
    apply hle.trans
    rcases (h.afterL z hk.1).2.2 hk.2 with hm|hm
    · omega
    · exact g.high hm
  · intro k hk
    obtain ⟨hn,_,_,hm⟩ := (h.afterR z hk.1).2 hk.2
    rw [update_of_ne hn,update_of_ne hvj]
    exact hm.elim (fun hx => by omega) g.low

end WLMI.Layer
end

/-! # DFS stack, its order and its stability under pivots -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

abbrev Stack (r n : ℕ) := List (Fin r × Fin r × Fin n)

inductive Prefix (S : Pair K r n) (x y : Wt r) (b : Height r) (c : Height n) (p q : Wt n) :
    Fin r → Stack r n → Prop
  | root {i : Fin r} : S.1.2 i = none → Prefix S x y b c p q i []
  | push {i j : Fin r} {f : Fin n} {u : Fin r} {e : Fin n} {st : Stack r n} : Matched S i j f → BestArc S x y b c p q u j e →
      Prefix S x y b c p q u st → Prefix S x y b c p q i ((u,j,e)::st)

variable {st : Stack r n}

theorem Good.higher (h : Good S x y a b c p q T)
    (hm : Matched S i j f) (g : BestArc S x y b c p q u j e) :
    a i < c e ∧ c e < a u := by
  rw [(h.pair hm).2.2.1]
  exact h.chain g

theorem Prefix.lift (s : Prefix S x y b c p q u st)
    (h : Good S x y a b c p q T) (z : BestArc S x y b c p q i j e)
    (hg : a i < a u) (hv : b v ≤ a i) :
    Prefix (slide S i j e v) x (boost y j) (update b j T) (update c e 0) p q u st := by
  induction s with
  | @root w hw =>
    have hwi : w ≠ i := by rintro rfl; omega
    exact .root (by simpa [slide,change,hwi] using hw)
  | @push w k g l t st hm hh _ ih =>
    have hw : w ≠ i := by rintro rfl; omega
    have hk := (h.pair hm).2.2.1
    have hp := h.chain z
    have hkj : k ≠ j := by rintro rfl; omega
    have hkv : k ≠ v := by rintro rfl; omega
    have hl := h.higher hm hh
    exact .push ⟨by simpa [slide,change,hw] using hm.1, by simpa [slide,change,hkj,hkv] using hm.2⟩
      (hh.preserve h z (by omega) _ _) (ih (by omega))

/-- A drop in lower ranks leaves the higher part of the stack unchanged. -/
theorem Prefix.lower (s : Prefix S x y b c p q u st) (h : Good S x y a b c p q T)
    {b' : Height r} {c' : Height n} {cut : ℕ} (hu : cut ≤ a u)
    (hb : ∀ j, b' j ≤ b j ∧ (cut ≤ b j → b' j = b j))
    (hc : ∀ e, c' e ≤ c e ∧ (cut ≤ c e → c' e = c e)) :
    Prefix S x y b' c' p q u st := by
  induction s with
  | root hw => exact .root hw
  | @push w k g l t st hm hh _ ih =>
    have hk := (h.pair hm).2.2.1
    have ht := h.higher hm hh
    have hg : BestArc S x y b' c' p q l k t := by
      refine ⟨hh.left,hh.right,?_,?_⟩
      · intro f hf; rw [(hc t).2 (by omega)]
        exact (hc f).1.trans (hh.high hf)
      · intro j hj; rw [(hb k).2 (by omega)]
        exact (hb j).1.trans (hh.low hj)
    exact .push hm hg (ih (by omega))

def dropB (S : Pair K r n) (b : Height r) (i : Fin r) (d : ℕ) : Height r :=
  fun v => if S.1.2 i = none then b v else if S.2.2 v = S.1.2 i then d else b v

theorem Good.dropB_le (h : Good S x y a b c p q T) {d : ℕ} (hd : d ≤ a i) (v : Fin r) :
    dropB S b i d v ≤ b v ∧ (a i < b v → dropB S b i d v = b v) := by
  unfold dropB
  cases he : S.1.2 i with
  | none => simp
  | some f =>
    by_cases hv : S.2.2 v = some f
    · have := (h.pair (i := i) (j := v) (e := f) ⟨he,hv⟩).2.2.1
      simp [hv]; omega
    · simp [hv]

theorem Good.stopRow (h : Good S x y a b c p q T) (hv : Valid D F S)
    {d : ℕ} (hp : 0 < d) (hd : d ≤ a i) (hs : ∀ e, Left S x p i e → c e < d) :
    Good S x y (update a i d) (dropB S b i d) c p q T := by
  refine ⟨h.l,h.r,?_,?_,?_,h.cap,?_⟩
  · intro u f hu
    by_cases he : u = i
    · subst u; simpa using hs f hu
    · simpa [he] using h.lt hu
  · exact fun hz => (h.dropB_le hd _).1.trans_lt (h.rt hz)
  · intro u; by_cases he : u = i <;> simp [he,hp,h.pos]
  · intro u v g hm
    obtain ⟨hu,hv',he,hg⟩ := h.pair hm
    refine ⟨hu,hv',?_,hg⟩
    by_cases hi : u = i
    · subst u; simp [dropB,hm.1,hm.2]
    · have hn : S.1.2 i ≠ some g := fun he => hi (hv.ba.unique hm.1 he)
      simp [dropB,hi,hm.2,Ne.symm hn,he]

theorem Good.stopCol (h : Good S x y a b c p q T)
    {d : ℕ} (hp : 0 < d) (hd : d ≤ c e) (hs : ∀ j, Right S y q j e → b j < d) :
    Good S x y a b (update c e d) p q T := by
  have hl (g : Fin n) : update c e d g ≤ c g := by by_cases he : g = e <;> simp [he,hd]
  refine ⟨h.l,h.r,fun hz => (hl _).trans_lt (h.lt hz),?_,h.pos,
    fun g => (hl g).trans_lt (h.cap _),?_⟩
  · intro v f hv
    by_cases he : f = e
    · subst f; simpa using hs v hv
    · simpa [he] using h.rt hv
  · intro u v g hm
    obtain ⟨hu,hv,he,hg⟩ := h.pair hm
    have hn : g ≠ e := by rintro rfl; omega
    exact ⟨hu,hv,he,by simpa [hn] using hg⟩

end WLMI.Layer
end

/-! # Unwinding the stack charges one pivot to every entering label -/
noncomputable section
namespace WLMI.Layer
open Function
variable {K : Type} [Field K] {r n : ℕ} {D F : Tab K r n} {S : Pair K r n}
  {x y : Wt r} {a b : Height r} {c : Height n} {p q : Wt n}
  {i j u v : Fin r} {e f : Fin n} {T : ℕ}

open Fast Finset

def alive {m : ℕ} (L : ℕ) (a : Height m) : ℕ := #(univ.filter fun i => L ≤ a i)

theorem retire {m : ℕ} {L d : ℕ} {a : Height m} {i : Fin m}
    (hi : L ≤ a i) (hd : d < L) :
    alive L (update a i d) + 1 = alive L a := by
  have he : (univ.filter fun j => L ≤ update a i d j) =
      (univ.filter fun j => L ≤ a j).erase i := by
    ext j
    by_cases h : j = i <;> simp [h,hd.not_ge]
  unfold alive
  rw [he,card_erase_add_one (by simp [hi])]

theorem unchanged {m : ℕ} {L d : ℕ} {a : Height m} {i : Fin m}
    (hi : L ≤ a i) (hd : L ≤ d) : alive L (update a i d) = alive L a := by
  unfold alive
  congr 1; ext j; by_cases h : j = i <;> simp [h,hi,hd]

def apart {m : ℕ} (d L : ℕ) (a : Height m) := ∀ i, a i < d ∨ L ≤ a i

theorem apart.set {m : ℕ} {d L z : ℕ} {a : Height m} (ha : apart d L a)
    (i : Fin m) (hz : z < d ∨ L ≤ z) : apart d L (update a i z) := by
  intro j
  by_cases he : j = i
  · simpa [he] using hz
  · simpa [he] using ha j

structure Band (S : Pair K r n) (a b : Height r) (c : Height n) (d L : ℕ) : Prop where
  src : apart d L a
  dst : apart d L b
  col : apart d L c
  sink : ∀ j, S.2.2 j = none → L ≤ b j

def switched (S : Pair K r n) (x y : Wt r) (a b : Height r) (c : Height n)
    (T : ℕ) (j i : Fin r) (e : Fin n) : Frame K r n :=
  (S,(x,boost y j),update a i T,update b j T,update c e 0)

/-- At a non-final step the next stack entry identifies the mate directly. -/
def applyArc (T : ℕ) (z : Frame K r n) (i j : Fin r) (e : Fin n)
    (v : Option (Fin r)) : Frame K r n :=
  let S := match v with
    | none => insertAt z.1 i j e
    | some k => slide z.1 i j e k
  switched S z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 T j i e

def rewind (T : ℕ) : Stack r n → Frame K r n → Frame K r n
  | [], z => z
  | (i,j,e)::st, z => rewind T st (applyArc T z i j e (st.head?.map fun t => t.2.1))

variable {L d : ℕ} {st : Stack r n}

theorem Band.insert (h : Band S a b c d L) (hd : 0 < d) (ht : L ≤ T)
    (i j : Fin r) (e : Fin n) :
    Band (insertAt S i j e) (update a i T) (update b j T) (update c e 0) d L := by
  refine ⟨h.src.set _ (.inr ht),h.dst.set _ (.inr ht),h.col.set _ (.inl hd),?_⟩
  intro v hv
  by_cases he : v = j
  · simp [insertAt,change,he] at hv
  · rw [update_of_ne he]
    exact h.sink _ (by simpa [insertAt,change,he] using hv)

theorem Band.slide (h : Band S a b c d L) (hd : 0 < d) (ht : L ≤ T)
    (i j : Fin r) (e : Fin n) (hv : L ≤ b v) :
    Band (slide S i j e v) (update a i T) (update b j T) (update c e 0) d L := by
  refine ⟨h.src.set _ (.inr ht),h.dst.set _ (.inr ht),h.col.set _ (.inl hd),?_⟩
  intro w hw
  by_cases he : w = j
  · simp [WLMI.slide,change,he] at hw
  rw [update_of_ne he]
  by_cases hn : w = v
  · exact hn.symm ▸ hv
  · exact h.sink _ (by simpa [WLMI.slide,change,he,hn] using hw)

def score (y : Wt r) := ∑ j, y j

theorem score_boost (y : Wt r) (j : Fin r) : score (boost y j) = score y + 1 := by
  have he : boost y j = fun v => y v + if v = j then 1 else 0 := by
    funext v; by_cases h : v = j <;> simp [h,boost]
  simp [he,score,sum_add_distrib]

structure Effect (D F : Tab K r n) (S : Pair K r n) (x y : Wt r) (a : Height r) (c : Height n)
    (p q : Wt n) (T d L : ℕ) (j : Fin r) (k : ℕ) (z : Frame K r n) : Prop where
  valid : Valid D F z.1
  ordered : Good z.1 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2 p q T
  band : Band z.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 d L
  card : (picked z.1.1.2).card = (picked S.1.2).card + 1
  keep : z.2.1.1 = x
  price : score z.2.1.2 = score y + k
  source : alive L z.2.2.1 = alive L a
  labels : alive L z.2.2.2.2 + k = alive L c
  left : Net S.1.1 z.1.1 (fun u => S.1.2 u = none)
  right : Net S.2.1 z.1.2 (fun v => v ≠ j ∧ S.2.2 v = none ∧ z.2.1.2 v = y v)

theorem rewind_ok (hv : Valid D F S) (h : Good S x y a b c p q T)
    (hb : Band S a b c d L) (hd : 0 < d) (hl : 0 < L) (ht : L ≤ T)
    (s : Prefix S x y b c p q i st) (z : BestArc S x y b c p q i j e)
    (hj : S.2.2 j = none) :
    Effect D F S x y a c p q T d L j (st.length+1)
      (rewind T ((i,j,e)::st) (S,(x,y),a,b,c)) := by
  induction st generalizing S y a b c i j e with
  | nil =>
    cases s with
    | root hi =>
      obtain ⟨hv',hc⟩ := hv.insert hi hj z.arc
      obtain ⟨h₁,h₂⟩ := h.chain z
      have h₃ := hb.sink j hj
      exact ⟨hv',h.insert z hv',hb.insert hd ht i j e,hc,rfl,by simpa [rewind,applyArc,switched] using score_boost y j,
        unchanged (a := a) (i := i) (by omega) ht,retire (a := c) (i := e) (by omega) hl,Net.last _ _ _ (fun _ _ h => h),
        Net.last _ _ _ (fun _ hn h => ⟨hn,h,by simp [rewind,applyArc,switched,boost,hn]⟩)⟩
  | cons g st ih =>
    rcases g with ⟨u,v,f⟩
    cases s with
    | @push _ _ m _ _ _ hm hg ss =>
      have he := (h.pair hm).2.2.1
      have hh := h.higher hm hg
      obtain ⟨h₁,h₂⟩ := h.chain z
      have h₃ := hb.sink j hj
      have hvj : v ≠ j := by rintro rfl; omega
      obtain ⟨hv',hc⟩ := hv.slide hm hj z.arc
      have hs' := ss.lift h z (v := v) (by omega) (by omega)
      have hh' := hg.preserve h z (by omega) (update S.1.2 i (some e))
        (update (update S.2.2 v none) j (some e))
      have rr := ih hv' (h.slide z hv') (hb.slide hd ht i j e (by omega))
        hs' hh' (by simp [WLMI.slide,change,hvj])
      rw [rewind]
      dsimp only [List.head?_cons,Option.map_some,applyArc,switched]
      refine ⟨rr.valid,rr.ordered,rr.band,rr.card.trans (congrArg (· + 1) hc),rr.keep,
        ?_,?_,?_,?_,?_⟩
      · rw [rr.price,score_boost,List.length_cons]
        push_cast
        ring
      · exact rr.source.trans (unchanged (by omega) ht)
      · rw [List.length_cons,← Nat.add_assoc _ (st.length+1),rr.labels]
        exact retire (by omega) hl
      · apply rr.left.one_step
        intro w hw
        have hw' : w ≠ i := by rintro rfl; simp [WLMI.slide,change] at hw
        exact ⟨hw',by simpa [WLMI.slide,change,hw'] using hw⟩
      · apply rr.right.one_step
        rintro w ⟨hw,hw',hy⟩
        have hn : w ≠ j := by rintro rfl; simp [WLMI.slide,change] at hw'
        exact ⟨hn,hn,by simpa [WLMI.slide,change,hn,hw] using hw',by simpa [boost,hn] using hy⟩

end WLMI.Layer
end
