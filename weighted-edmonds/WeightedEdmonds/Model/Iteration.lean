import WeightedEdmonds.Model.Field

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {n : X → ℕ}

theorem Bits.uniform (hn : Small E n) {a : (x : X) → Fin (n x) → ℕ}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      Bits D (fun y => a (σ y) (i y))) :
    ∃ b, Bits E b ∧ ∀ x i, a x i ≤ b x := by
  obtain ⟨c,h⟩ := ha (E.to_index hn) Sigma.snd (E.counter hn)
  exact ⟨_,((Bits.self E).add (.const 2)).pow c,fun x i => h ⟨x,i⟩⟩

theorem Small.uniform (hn : Small E n) {a : (x : X) → Fin (n x) → ℕ}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      Small D (fun y => a (σ y) (i y))) :
    ∃ b, Small E b ∧ ∀ x i, a x i ≤ b x := by
  obtain ⟨c,h⟩ := ha (E.to_index hn) Sigma.snd (E.counter hn)
  exact ⟨_,((Small.self E).add (.const 2)).pow c,fun x i => h ⟨x,i⟩⟩

theorem N.loop (hn : N E n) {a : X → ℕ → ℕ}
    (h0 : N E (fun x => a x 0))
    (step : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → (∀ y, i y < n (σ y)) →
        N D (fun y => a (σ y) (i y)) → N D (fun y => a (σ y) (i y + 1)))
    (bound : ∃ b, Small E b ∧ ∀ x i, i ≤ n x → a x i ≤ b x) :
    N E (fun x => a x (n x)) := by
  obtain ⟨b,hb,h⟩ := bound
  refine ⟨?_,hb.mono fun x => h x _ le_rfl⟩
  apply P.loop hn (a := fun x i => .nat (a x i)) h0.code
  · intro _ σ _ e i hi lt hp
    exact (step e i hi lt ⟨hp,(hb.comp e).mono (fun y => h _ _ (lt y).le)⟩).code
  · exact ⟨_,hb.nb.bits,fun x i hi => by rw [Val.height]; exact nb_mono (h x i hi)⟩

theorem I.loop (hn : N E n) {a : X → ℕ → ℤ}
    (h0 : I E (fun x => a x 0))
    (step : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → (∀ y, i y < n (σ y)) →
        I D (fun y => a (σ y) (i y)) → I D (fun y => a (σ y) (i y + 1)))
    (bound : ∃ b, Bits E b ∧ ∀ x i, i ≤ n x → ib (a x i) ≤ b x) :
    I E (fun x => a x (n x)) := by
  apply P.loop hn (a := fun x i => .int (a x i)) h0.code step
  simp only [Val.height]
  exact bound

variable [Work S]

theorem F.loop (hn : N E n) {a : (x : X) → ℕ → S.k (χ x)}
    (h0 : F E (fun x => a x 0))
    (step : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → (∀ y, i y < n (σ y)) →
        F D (fun y => a (σ y) (i y)) → F D (fun y => a (σ y) (i y + 1)))
    (bound : ∃ b, Bits E b ∧ ∀ x i, i ≤ n x → hgt (S.H (χ x)) (a x i) ≤ b x) :
    F E (fun x => a x (n x)) := by
  obtain ⟨b,hb,h⟩ := bound
  refine ⟨?_,hb.mono fun x => h x _ le_rfl⟩
  apply P.loop hn (a := fun x i => enc (S.H (χ x)) (a x i)) h0.code
  · intro _ σ _ e i hi lt hp
    exact (step e i hi lt ⟨hp,(hb.comp e).mono (fun y => h _ _ (lt y).le)⟩).code
  · exact ⟨_,hb,fun x i hi => (height_enc (S.H (χ x)) _).trans (h x i hi)⟩

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {n : X → ℕ}

theorem N.sum (hn : N E n) {a : (x : X) → Fin (n x) → ℕ}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      N D (fun y => a (σ y) (i y))) :
    N E (fun x => ∑ i, a x i) := by
  let A (x : X) (j : ℕ) := if h : j < n x then a x ⟨j,h⟩ else 0
  let s (x : X) (j : ℕ) := ∑ i ∈ Finset.range j, A x i
  have he : ∀ x, s x (n x) = ∑ i, a x i := by
    intro x
    rw [show s x (n x) = _ from (Fin.sum_univ_eq_sum_range (A x) (n x)).symm]
    apply Fintype.sum_congr
    intro i
    exact dif_pos i.isLt
  refine N.congr (f := fun x => s x (n x)) ?_ he
  apply N.loop (a := s) hn
  · exact (N.const 0).congr (fun _ => by simp [s])
  · intro Y σ D e i hi lt hs
    have hj := ha e (fun y => ⟨i y,lt y⟩) hi
    exact (hs.add hj).congr fun y => by simp [s,Finset.sum_range_succ,A,lt y]
  · obtain ⟨b,hb,ha'⟩ := Small.uniform hn.small (a := fun x i => (a x i))
      (fun e i h => (ha e i h).small)
    refine ⟨_,(Small.const 2).add (hn.small.mul (hb.add (.const 1))),
      fun x j hj => ?_⟩
    have aux : (s x j) ≤ 2 + j*(b x+1) := by
      induction j with
      | zero =>
        simp only [s,Finset.range_zero,Finset.sum_empty,Nat.zero_mul,Nat.add_zero]
        exact show 0 ≤ 2 from Nat.zero_le _
      | succ i ih =>
        have lt : i < n x := hj
        have hi := ih lt.le
        unfold s at *
        rw [Finset.sum_range_succ, show A x i = a x ⟨i,lt⟩ from dif_pos lt, Nat.succ_mul, ←Nat.add_assoc]
        exact Nat.add_le_add hi ((ha' x ⟨i,lt⟩).trans (Nat.le_add_right ..))
    exact aux.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

theorem N.sum_finset {ι : Type} (s : Finset ι) {a : X → ι → ℕ}
    (ha : ∀ i ∈ s, N E (fun x => a x i)) :
    N E (fun x => ∑ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (N.const 0).congr (fun _ => by simp)
  | @insert i s hi ih =>
    exact ((ha i (Finset.mem_insert_self ..)).add
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))).congr fun _ =>
      (Finset.sum_insert hi).symm

theorem N.sum_const {ι : Type} [Fintype ι] {a : X → ι → ℕ}
    (ha : ∀ i, N E (fun x => a x i)) :
    N E (fun x => ∑ i, a x i) := N.sum_finset _ (fun i _ => ha i)

theorem I.sum (hn : N E n) {a : (x : X) → Fin (n x) → ℤ}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      I D (fun y => a (σ y) (i y))) :
    I E (fun x => ∑ i, a x i) := by
  let A (x : X) (j : ℕ) := if h : j < n x then a x ⟨j,h⟩ else 0
  let s (x : X) (j : ℕ) := ∑ i ∈ Finset.range j, A x i
  have he : ∀ x, s x (n x) = ∑ i, a x i := by
    intro x
    rw [show s x (n x) = _ from (Fin.sum_univ_eq_sum_range (A x) (n x)).symm]
    apply Fintype.sum_congr
    intro i
    exact dif_pos i.isLt
  refine I.congr (f := fun x => s x (n x)) ?_ he
  apply I.loop (a := s) hn
  · exact (I.const 0).congr (fun _ => by simp [s])
  · intro Y σ D e i hi lt hs
    have hj := ha e (fun y => ⟨i y,lt y⟩) hi
    exact (hs.add hj).congr fun y => by simp [s,Finset.sum_range_succ,A,lt y]
  · obtain ⟨b,hb,ha'⟩ := Bits.uniform hn.small (a := fun x i => ib (a x i))
      (fun e i h => (ha e i h).bits)
    refine ⟨_,(Bits.const 2).add (hn.small.bits.mul (hb.add (.const 1))),
      fun x j hj => ?_⟩
    have aux : ib (s x j) ≤ 2 + j*(b x+1) := by
      induction j with
      | zero =>
        simp only [s,Finset.range_zero,Finset.sum_empty,Nat.zero_mul,Nat.add_zero]
        exact show ib (0:ℤ) ≤ 2 by decide
      | succ i ih =>
        have lt : i < n x := hj
        have hi := ih lt.le
        unfold s at *
        rw [Finset.sum_range_succ, show A x i = a x ⟨i,lt⟩ from dif_pos lt, Nat.succ_mul, ←Nat.add_assoc]
        have hu := ha' x ⟨i,lt⟩
        have h0 := ib_add (∑ j ∈ Finset.range i, A x j) (a x ⟨i,lt⟩)
        omega
    exact aux.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

variable [Work S]
theorem F.sum (hn : N E n) {a : (x : X) → Fin (n x) → S.k (χ x)}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      F D (fun y => a (σ y) (i y))) :
    F E (fun x => ∑ i, a x i) := by
  let A (x : X) (j : ℕ) := if h : j < n x then a x ⟨j,h⟩ else 0
  let s (x : X) (j : ℕ) := ∑ i ∈ Finset.range j, A x i
  have he : ∀ x, s x (n x) = ∑ i, a x i := by
    intro x
    rw [show s x (n x) = _ from (Fin.sum_univ_eq_sum_range (A x) (n x)).symm]
    apply Fintype.sum_congr
    intro i
    exact dif_pos i.isLt
  refine F.congr (f := fun x => s x (n x)) ?_ he
  apply F.loop (a := s) hn
  · exact (F.zero).congr (fun _ => by simp [s])
  · intro Y σ D e i hi lt hs
    have hj := ha e (fun y => ⟨i y,lt y⟩) hi
    exact (hs.add hj).congr fun y => by simp [s,Finset.sum_range_succ,A,lt y]
  · obtain ⟨b,hb,ha'⟩ := Bits.uniform hn.small (a := fun x i => hgt (S.H (χ x)) (a x i))
      (fun e i h => (ha e i h).bits)
    refine ⟨_,(Bits.const 2).add (hn.small.bits.mul (hb.add (.const 1))),
      fun x j hj => ?_⟩
    have aux : hgt (S.H (χ x)) (s x j) ≤ 2 + j*(b x+1) := by
      induction j with
      | zero =>
        simp only [s,Finset.range_zero,Finset.sum_empty,Nat.zero_mul,Nat.add_zero]
        exact hgt_zero (S.H (χ x)) (S.k (χ x))
      | succ i ih =>
        have lt : i < n x := hj
        have hi := ih lt.le
        unfold s at *
        rw [Finset.sum_range_succ, show A x i = a x ⟨i,lt⟩ from dif_pos lt, Nat.succ_mul, ←Nat.add_assoc]
        have hu := ha' x ⟨i,lt⟩
        have h0 := hgt_add (S.H (χ x)) (∑ j ∈ Finset.range i, A x j) (a x ⟨i,lt⟩)
        omega
    exact aux.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

theorem F.sum_finset {ι : Type} (s : Finset ι) {a : (x : X) → ι → S.k (χ x)}
    (ha : ∀ i ∈ s, F E (fun x => a x i)) :
    F E (fun x => ∑ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (F.zero).congr (fun _ => by simp)
  | @insert i s hi ih =>
    exact ((ha i (Finset.mem_insert_self ..)).add
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))).congr fun _ =>
      (Finset.sum_insert hi).symm

theorem F.sum_const {ι : Type} [Fintype ι] {a : (x : X) → ι → S.k (χ x)}
    (ha : ∀ i, F E (fun x => a x i)) :
    F E (fun x => ∑ i, a x i) := F.sum_finset _ (fun i _ => ha i)

theorem F.prod (hn : N E n) {a : (x : X) → Fin (n x) → S.k (χ x)}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      F D (fun y => a (σ y) (i y))) :
    F E (fun x => ∏ i, a x i) := by
  let A (x : X) (j : ℕ) := if h : j < n x then a x ⟨j,h⟩ else 0
  let s (x : X) (j : ℕ) := ∏ i ∈ Finset.range j, A x i
  have he : ∀ x, s x (n x) = ∏ i, a x i := by
    intro x
    rw [show s x (n x) = _ from (Fin.prod_univ_eq_prod_range (A x) (n x)).symm]
    apply Fintype.prod_congr
    intro i
    exact dif_pos i.isLt
  refine F.congr (f := fun x => s x (n x)) ?_ he
  apply F.loop (a := s) hn
  · exact (F.one).congr (fun _ => by simp [s])
  · intro Y σ D e i hi lt hs
    have hj := ha e (fun y => ⟨i y,lt y⟩) hi
    exact (hs.mul hj).congr fun y => by simp [s,Finset.prod_range_succ,A,lt y]
  · obtain ⟨b,hb,ha'⟩ := Bits.uniform hn.small (a := fun x i => hgt (S.H (χ x)) (a x i))
      (fun e i h => (ha e i h).bits)
    refine ⟨_,(Bits.const 2).add (hn.small.bits.mul (hb.add (.const 1))),
      fun x j hj => ?_⟩
    have aux : hgt (S.H (χ x)) (s x j) ≤ 2 + j*(b x+1) := by
      induction j with
      | zero =>
        simp only [s,Finset.range_zero,Finset.prod_empty,Nat.zero_mul,Nat.add_zero]
        exact hgt_one (S.H (χ x)) (S.k (χ x))
      | succ i ih =>
        have lt : i < n x := hj
        have hi := ih lt.le
        unfold s at *
        rw [Finset.prod_range_succ, show A x i = a x ⟨i,lt⟩ from dif_pos lt, Nat.succ_mul, ←Nat.add_assoc]
        have hu := ha' x ⟨i,lt⟩
        have h0 := hgt_mul (S.H (χ x)) (∏ j ∈ Finset.range i, A x j) (a x ⟨i,lt⟩)
        omega
    exact aux.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _)

theorem F.prod_finset {ι : Type} (s : Finset ι) {a : (x : X) → ι → S.k (χ x)}
    (ha : ∀ i ∈ s, F E (fun x => a x i)) :
    F E (fun x => ∏ i ∈ s, a x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (F.one).congr (fun _ => by simp)
  | @insert i s hi ih =>
    exact ((ha i (Finset.mem_insert_self ..)).mul
      (ih fun j hj => ha j (Finset.mem_insert_of_mem hj))).congr fun _ =>
      (Finset.prod_insert hi).symm

theorem F.prod_const {ι : Type} [Fintype ι] {a : (x : X) → ι → S.k (χ x)}
    (ha : ∀ i, F E (fun x => a x i)) :
    F E (fun x => ∏ i, a x i) := F.prod_finset _ (fun i _ => ha i)

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {n : X → ℕ} [Work S]
    {f : (x : X) → S.k (χ x)} {z : X → ℤ}
theorem F.pow (hf : F E f) (hn : N E n) : F E (fun x => f x ^ n x) :=
  (F.prod hn (a := fun x _ => f x) (fun e _ _ => hf.comp e)).congr fun x => by simp
theorem F.pow_const (hf : F E f) (m : ℕ) : F E (fun x => f x ^ m) := hf.pow (.const m)
theorem F.integer (m : ℤ) : F E (fun x => (m:S.k (χ x))) := by
  by_cases e : 0 ≤ m
  · have hi : ((m.toNat:ℕ):ℤ) = m := by omega
    exact (F.const m.toNat).congr fun x => by simpa only [Int.cast_natCast] using congrArg (Int.cast (R := S.k (χ x))) hi
  · have hi : -(((-m).toNat:ℕ):ℤ) = m := by omega
    exact (F.const (-m).toNat).neg.congr fun x =>
      by simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (Int.cast (R := S.k (χ x))) hi

theorem F.sum_range (hn : N E n) {a : (x : X) → ℕ → S.k (χ x)}
    (ha : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : Y → ℕ, N D i → (∀ y, i y < n (σ y)) →
      F D (fun y => a (σ y) (i y))) :
    F E (fun x => ∑ i ∈ Finset.range (n x), a x i) :=
  (F.sum hn (a := fun x i => a x i.val)
    (fun e i h => ha e _ h (fun y => (i y).isLt))).congr fun _ => Fin.sum_univ_eq_sum_range ..

omit [Work S] in
theorem B.all_finset {ι : Type} (s : Finset ι) {p : X → ι → Prop}
    (hp : ∀ i ∈ s, B E (fun x => p x i)) :
    B E (fun x => ∀ i ∈ s, p x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (B.const True).congr (fun _ => by simp)
  | @insert i s _ ih =>
    exact ((hp i (Finset.mem_insert_self ..)).and
      (ih fun j hj => hp j (Finset.mem_insert_of_mem hj))).congr fun x => by simp

omit [Work S] in
theorem B.all_const {ι : Type} [Fintype ι] {p : X → ι → Prop}
    (hp : ∀ i, B E (fun x => p x i)) :
    B E (fun x => ∀ i, p x i) :=
  (B.all_finset Finset.univ (p := p) (fun i _ => hp i)).congr fun x => by simp

omit [Work S] in
theorem B.ex_const {ι : Type} [Fintype ι] {p : X → ι → Prop}
    (hp : ∀ i, B E (fun x => p x i)) :
    B E (fun x => ∃ i, p x i) := by
  classical
  exact (B.all_const (p := fun x i => ¬ p x i) (fun i => (hp i).not)).not.congr
    fun _ => by simp

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

open scoped Classical

export Cost (first first_le first_ok first_min first_lt_iff)

variable {n : X → ℕ} {p : (x : X) → Fin (n x) → Prop}

theorem N.first (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      B D (fun y => p (σ y) (i y))) :
    N E (fun x => UCost.first (n x) (p x)) := by
  apply N.loop (a := fun x => Cost.Scan.seek (n x) (p x)) hn hn
  · intro Y σ D e i hi hl hs
    have h := hp e (fun y => ⟨i y,hl y⟩) hi
    exact (N.branch (hs.eq (hn.comp e)) (N.branch h hi (hn.comp e)) hs).congr
      fun y => by rw [Cost.Scan.seek,dif_pos (hl y)]
  · exact ⟨_,hn.small,fun _ _ _ => Cost.Scan.bound ..⟩

theorem B.ex (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      B D (fun y => p (σ y) (i y))) :
    B E (fun x => ∃ i, p x i) :=
  ((N.first hn hp).lt hn).congr fun _ => first_lt_iff

theorem B.all (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      B D (fun y => p (σ y) (i y))) :
    B E (fun x => ∀ i, p x i) :=
  (B.ex hn (p := fun x i => ¬p x i) (fun e i h => (hp e i h).not)).not.congr fun _ => by simp

theorem N.select (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y => (i y).val) →
      B D (fun y => p (σ y) (i y)))
    (exists_good : ∀ x, ∃ i, p x i) :
    ∃ i : (x : X) → Fin (n x), N E (fun x => (i x).val) ∧ ∀ x, p x (i x) := by
  have h (x : X) := first_lt_iff.mpr (exists_good x)
  exact ⟨fun x => ⟨_,h x⟩,N.first hn hp,fun x => first_ok (h x)⟩

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

export Cost (radix)

variable {n m : X → ℕ} {t : ℕ}

theorem N.combine (hn : N E n) {i : (x : X) → Fin (m x)} {j : (x : X) → Fin (n x)}
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val)) :
    N E (fun x => (finProdFinEquiv (i x,j x)).val) := hj.add (hn.mul hi)

theorem N.decompose (hn : N E n) {i : (x : X) → Fin (m x*n x)}
    (hi : N E (fun x => (i x).val)) :
    N E (fun x => (finProdFinEquiv.symm (i x)).1.val) ∧
    N E (fun x => (finProdFinEquiv.symm (i x)).2.val) := ⟨hi.div hn,hi.mod hn⟩

theorem N.radix (hn : N E n) {f : (x : X) → Fin t → Fin (n x)}
    (hf : ∀ i, N E (fun x => (f x i).val)) :
    N E (fun x => (UCost.radix (n x) t (f x)).val) := by
  induction t with
  | zero =>
    apply (N.const 0).congr
    intro x
    have h := (UCost.radix (n x) 0 (f x)).isLt
    have := h.trans_eq (pow_zero _)
    omega
  | succ t ih =>
    exact (ih (f := fun x j => f x j.succ) (fun i => hf i.succ)).add
      ((hn.pow t).mul (hf 0))

theorem N.unradix (hn : N E n) {j : (x : X) → Fin (n x ^ t)}
    (hj : N E (fun x => (j x).val)) :
    ∀ i, N E (fun x => ((UCost.radix (n x) t).symm (j x) i).val) := by
  induction t with
  | zero => intro i; exact Fin.elim0 i
  | succ t ih =>
    intro i
    let r (x : X) := finProdFinEquiv.symm (finCongr (pow_succ' (n x) t) (j x))
    change N E (fun x => (Fin.cons (α := fun _ => Fin (n x)) (r x).1 ((UCost.radix (n x) t).symm (r x).2) i).val)
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact hj.div (hn.pow t)
    | succ i => simp only [Fin.cons_succ]; exact ih (j := fun x => (r x).2) (hj.mod (hn.pow t)) i

variable {q : (x : X) → (Fin t → Fin (n x)) → Prop}

theorem B.ex_tuple (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin t → Fin (n (σ y)), (∀ j, N D (fun y => (i y j).val)) →
      B D (fun y => q (σ y) (i y))) : B E (fun x => ∃ i, q x i) := by
  apply B.congr (p := fun x => ∃ j, q x ((UCost.radix (n x) t).symm j))
  · apply B.ex (hn.pow t)
    intro Y σ D e j hj
    exact hp e _ (N.unradix (hn.comp e) (j := j) hj)
  · intro x
    exact (UCost.radix (n x) t).exists_congr_left.symm

theorem N.select_tuple (hn : N E n)
    (hp : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      ∀ i : (y : Y) → Fin t → Fin (n (σ y)), (∀ j, N D (fun y => (i y j).val)) →
      B D (fun y => q (σ y) (i y))) (he : ∀ x, ∃ i, q x i) :
    ∃ i : (x : X) → Fin t → Fin (n x), (∀ j, N E (fun x => (i x j).val)) ∧ ∀ x, q x (i x) := by
  obtain ⟨j,hj,h⟩ := N.select (hn.pow t)
    (p := fun x j => q x ((UCost.radix (n x) t).symm j))
    (fun g j hj => hp g _ (N.unradix (hn.comp g) (j := j) hj))
    (fun x => (UCost.radix (n x) t).exists_congr_left.symm.mpr (he x))
  exact ⟨_,N.unradix hn (j := j) hj,h⟩

end UCost

end

noncomputable section
namespace UCost
open Cost (Val Prog Result Op nb ib)

variable {S : Spec} {X Y Z : Type} {χ : X → S.I} {E : Env S χ}
  {σ : Y → X} {D : Env S (χ ∘ σ)} {τ : Z → Y} {U : Env S (χ ∘ σ ∘ τ)}

variable {p : X → Prop} {r : (x : X) → Val (S.K (χ x)) → Prop}

theorem From.restrict (e : From E σ D) (hp : ∀ y, p (σ y)) :
    From (E.pull (@Subtype.val _ p)) (fun y => ⟨σ y,hp y⟩) D :=
  ⟨e.read,e.size,e.bits⟩

theorem HasRun.split (h : B E p)
    (l : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, p (σ y)) → HasRun D (fun y => r (σ y)))
    (b : ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
      (∀ y, ¬ p (σ y)) → HasRun D (fun y => r (σ y))) :
    HasRun E r := by
  classical
  obtain ⟨a,ha,h₁⟩ := l (E.to_pull (@Subtype.val _ p)) (fun y => y.2)
  obtain ⟨c,hc,h₂⟩ :=
    b (E.to_pull (@Subtype.val _ (fun x => ¬p x))) (fun y => y.2)
  refine ⟨fun x => if hx : p x then a ⟨x,hx⟩ else c ⟨x,hx⟩,?_,?_⟩
  · apply P.split h
    · intro Y σ D e ht
      exact (ha.comp (e.restrict ht)).congr fun y => by rw [dif_pos (ht y)]
    · intro Y σ D e ht
      exact (hc.comp (e.restrict (p := fun x => ¬p x) ht)).congr fun y => by rw [dif_neg (ht y)]
  · intro x
    dsimp only
    split
    · next hx => exact h₁ ⟨x,hx⟩
    · next hx => exact h₂ ⟨x,hx⟩

end UCost

end
