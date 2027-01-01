import WLMI.Fallback.SolverCost

/-! # Simultaneous bounded correction of a feasible price vector -/
noncomputable section
namespace WLMI.Damp
open Finset Function
variable {n : ℕ}
abbrev Graph (n : ℕ) := Fin n → Fin n → Option ℝ
abbrev State (n : ℕ) := Wt n × (Fin n → Bool)
variable {g : Graph n} {x y : State n} {s : Wt n} {B : ℝ} {i j : Fin n} {w : ℝ}

def edge (g : Graph n) (s : Wt n) (i j : Fin n) :=
  ∀ w, g i j = some w → s j ≤ s i + w

structure Fits (g : Graph n) (s : Wt n) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  pos : ∀ i j w, g i j = some w → 0 ≤ w
  min : ∀ i j w, g i j = some w → s j ≤ s i + w + B

def relax (g : Graph n) (x : State n) (i : Fin n) : State n :=
  (fun j => match g i j with
    | none => x.1 j
    | some u => if x.1 i + u ≤ x.1 j then x.1 i + u else x.1 j,
    fun j => if j = i then true else x.2 j)

def offer (x : State n) (i : Fin n) : Cand (Fin n) :=
  if x.2 i then none else some (price (x.1 i),i)

def step (g : Graph n) (x : State n) : State n ⊕ Wt n :=
  match scan (offer x) with
  | none => .inr x.1
  | some (_,i) => .inl (relax g x i)

def limit (g : Graph n) (s : Wt n) :=
  (loop (step g) (n+1) (s,fun _ => false)).getD s

def mark (x : State n) := univ.filter fun i => x.2 i = true

structure OK (g : Graph n) (s : Wt n) (B : ℝ) (x : State n) : Prop where
  cap : ∀ i, x.1 i ≤ s i
  low : ∀ i, s i - (mark x).card * B ≤ x.1 i
  done : ∀ i, x.2 i = true → ∀ j, edge g x.1 i j
  order : ∀ i, x.2 i = true → ∀ j, x.2 j = false → x.1 i ≤ x.1 j

theorem found {u : Key × Fin n} (h : scan (offer x) = some u) :
    x.2 u.2 = false ∧ ∀ j, x.2 j = false → x.1 u.2 ≤ x.1 j := by
  obtain ⟨i,hi⟩ := scan_mem h
  unfold offer at hi
  split at hi
  · contradiction
  rename_i he
  obtain rfl := Option.some.inj hi
  refine ⟨by simpa using he,?_⟩
  intro j hj
  obtain ⟨v,hv,hl⟩ := scan_le (f:=offer x) (i:=j) (z:=(price (x.1 j),j))
    (by simp [offer,hj])
  rw [h] at hv
  rw [← Option.some.inj hv] at hl
  exact real_mono hl

theorem mark_relax (g : Graph n) (hi : x.2 i = false) :
    (mark (relax g x i)).card = (mark x).card + 1 := by
  have he : mark (relax g x i) = insert i (mark x) := by
    ext j; by_cases h : j = i <;> simp [mark,relax,h]
  rw [he,card_insert_of_notMem (by simp [mark,hi])]

theorem advance (hg : Fits g s B) (h : OK g s B x) (hi : x.2 i = false)
    (hl : ∀ j, x.2 j = false → x.1 i ≤ x.1 j) : OK g s B (relax g x i) := by
  let y := relax g x i
  have hp (j) : y.1 j = x.1 j ∨
      ∃ w, g i j = some w ∧ y.1 j = x.1 i + w ∧ y.1 j ≤ x.1 j := by
    dsimp only [y,relax]
    cases hh : g i j with
    | none => exact .inl rfl
    | some w =>
      simp only
      split
      · exact .inr ⟨w,rfl,rfl,by assumption⟩
      · exact .inl rfl
  have ht (j) : y.1 j ≤ x.1 j := (hp j).elim (fun h => h.le) fun ⟨_,_,_,h⟩ => h
  have hn j (hj : x.2 j = false) : x.1 i ≤ y.1 j := by
    rcases hp j with h'|⟨w,hw,h',_⟩
    · exact (hl j hj).trans_eq h'.symm
    · rw [h']; exact le_add_of_nonneg_right (hg.pos _ _ _ hw)
  have he (j) (hj : y.2 j = true) : y.1 j = x.1 j ∧ x.1 j ≤ x.1 i := by
    have hh : x.1 j ≤ x.1 i := by
      by_cases h' : j = i
      · exact le_of_eq (congrArg x.1 h')
      · exact h.order _ (by simpa [y,relax,h'] using hj) i hi
    refine ⟨le_antisymm (ht j) ?_,hh⟩
    rcases hp j with h'|⟨w,hw,h',_⟩
    · exact h'.ge
    · rw [h']; exact hh.trans (le_add_of_nonneg_right (hg.pos _ _ _ hw))
  refine ⟨fun j => (ht j).trans (h.cap j),?_,?_,?_⟩
  · intro j
    rw [mark_relax g hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    change _ ≤ y.1 j
    rcases hp j with h'|⟨w,hw,h',_⟩
    · linarith [h.low j,hg.nonneg]
    · linarith [h.low i,hg.min _ _ _ hw]
  · intro k hk j w hw
    change y.1 j ≤ y.1 k + w
    rw [(he k hk).1]
    by_cases hki : k = i
    · subst k
      simp only [y,relax,hw]
      split <;> linarith
    · have h' : x.2 k = true := by simpa [relax,hki] using hk
      exact (ht j).trans (h.done _ h' _ _ hw)
  · intro k hk j hj
    have h' : x.2 j = false := by
      by_cases hji : j = i
      · exact hji.symm ▸ hi
      · simpa [relax,hji] using hj
    exact (ht k).trans ((he k hk).2.trans (hn j h'))

structure Done (g : Graph n) (s : Wt n) (B : ℝ) (t : Wt n) : Prop where
  upper : ∀ i, t i ≤ s i
  lower : ∀ i, s i - n * B ≤ t i
  good : ∀ i j, edge g t i j

theorem mark_le (x : State n) : (mark x).card ≤ n :=
  (card_le_univ _).trans_eq (Fintype.card_fin n)

theorem finish (h : Fits g s B) : Done g s B (limit g s) := by
  have h₁ : ∀ x, OK g s B x →
      (∀ y, step g x = Sum.inl y → OK g s B y ∧ n - (mark y).card < n - (mark x).card) ∧
      (∀ z, step g x = Sum.inr z → Done g s B z) := by
    intro x hx
    unfold step
    cases he : scan (offer x) with
    | none =>
      refine ⟨by simp,fun z hz => ?_⟩
      have hz' : x.1 = z := Sum.inr.inj hz
      subst z
      refine ⟨hx.cap,fun i => (sub_le_sub_left
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mark_le x)) h.nonneg) _).trans (hx.low i),?_⟩
      intro i
      apply hx.done
      by_contra! hi
      obtain ⟨_,hh,_⟩ := scan_le (f:=offer x) (i:=i) (z:=(price (x.1 i),i))
        (by simp [offer,hi])
      rw [he] at hh
      contradiction
    | some u =>
      obtain ⟨hi,hl⟩ := found he
      refine ⟨fun y hy => ?_,by simp⟩
      have hy' : relax g x u.2 = y := Sum.inl.inj hy
      subst y
      have := mark_le (relax g x u.2)
      rw [mark_relax _ hi] at this ⊢
      exact ⟨advance h hx hi hl,by omega⟩
  have h₀ : OK g s B (s,fun _ => false) :=
    ⟨fun _ => le_rfl,fun i => by simp [mark],by simp,by simp⟩
  obtain ⟨t,he,ht⟩ := loop_total (m:=fun x => n - (mark x).card) h₁ h₀
    (k:=n+1) (by omega)
  rw [limit,he]
  exact ht

end WLMI.Damp
end

/-! # The correction routine takes quadratic time in an explicit graph -/
noncomputable section
namespace WLMI.Damp
open Model Model.Build
variable {n : ℕ} {K : Type} [Field K] [DecidableEq K]

abbrev Local (n : ℕ) := Graph n × State n × Fin n

def relaxCode : Build K (fun z : Local n => relax z.1 z.2.1 z.2.2) (500*(n+1)) := by
  apply Build.limit
  · unfold relax
    apply pair
    · apply table
      refine' (casesO (K := K)
        (p := fun z : Local n × Fin n => z.1.1 z.1.2.2 z.2)
        (f := fun z => z.1.2.1.1 z.2)
        (g := fun z u => if z.1.2.1.1 z.1.2.2 + u ≤ z.1.2.1.1 z.2 then
          z.1.2.1.1 z.1.2.2 + u else z.1.2.1.1 z.2) _ _ _).equal _
      rotate_left 3
      · scalar
      · scalar
      · scalar
      · intro z; cases z.1.1 z.1.2.2 z.2 <;> rfl
    · apply table
      apply Build.cond
      · scalar
      · exact atom .yes
      · scalar
  · norm_num; omega

def stepCode : Build K (fun z : Graph n × State n => step z.1 z.2) (1000*(n+1)) := by
  apply Build.limit
  · refine' (casesO (K := K) (p := fun z : Graph n × State n => scan (offer z.2))
      (f := fun z => (Sum.inr z.2.1 : State n ⊕ Wt n))
      (g := fun z u => Sum.inl (relax z.1 z.2 u.2)) _ _ _).equal _
    rotate_left 3
    · apply scanCode
      unfold offer
      apply Build.branch <;> scalar
    · scalar
    · apply Build.left
      apply Build.seq (q:=relaxCode) (f:=fun z : (Graph n × State n) × Key × Fin n =>
        (z.1.1,z.1.2,z.2.2))
      scalar
    · intro z; unfold step; cases scan (offer z.2) <;> rfl
  · norm_num; omega

def limitCode : Build K (fun z : Graph n × Wt n => Damp.limit z.1 z.2) (2000*(n+1)^2) := by
  apply Build.limit
  · unfold Damp.limit
    apply getD
    · apply bounded
      · apply pair
        · scalar
        · apply table; exact atom .no
      · apply Build.seq (q:=stepCode) (f:=fun z : (Graph n × Wt n) × State n => (z.1.1,z.2))
        scalar
    · scalar
  · norm_num; ring_nf; omega

end WLMI.Damp
end
