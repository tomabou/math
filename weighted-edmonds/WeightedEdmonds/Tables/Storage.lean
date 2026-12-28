import WeightedEdmonds.Model.Table
import WeightedEdmonds.Tables.Evaluation

/-! Uniform sparse-table addressing across all working fields. -/
noncomputable section
namespace UCost.Sparse
export Cost.Sparse (Row Space cube decode pack before index index_eq index_lt atSlot
  field labels powers decode_address bound height_vec height_cube height_pack)
variable {Ω : Spec} {X : Type} {χ : X → Ω.I} {s d : ℕ} {E : Env Ω χ} {n p b : X → ℕ}

def RowAt (E : Env Ω χ) (a : (x : X) → Row s d (n x)) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env Ω (χ ∘ σ)}, From E σ D →
    ∀ (i : (y : Y) → Fin (n (σ y))), N D (fun y => (i y).val) →
      N D (fun y => ((a (σ y)).val (i y)).val)

theorem bound_bits (hn : Small E n) (hp : Small E p) (hb : Bits E b) :
    Bits E (fun x => bound (n x) (p x) d (b x)) :=
  (hn.bits.add (.const 1)).nb.max
    ((Bits.const (nb (d+1))).max (hp.bits.nb.max hb))

end UCost.Sparse

end

/-! Fixed-depth rectangular arrays. All indexing operations are charged. -/

noncomputable section
namespace UCost.Sparse

variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} {s : ℕ}
    {E : Env Ω χ} {σ : Y → X} {D : Env Ω (χ ∘ σ)} {n : X → ℕ}
    {f : (x : X) → (Fin s → Fin (n x)) → Val (Ω.K (χ x))}

def Tuple (E : Env Ω χ) (r : (x : X) → Fin s → Fin (n x)) :=
  ∀ j, N E (fun x => (r x j).val)

theorem Tuple.comp {r : (x : X) → Fin s → Fin (n x)}
    (hr : Tuple E r) (h : From E σ D) :
    Tuple D (fun y => r (σ y)) := fun j => (hr j).comp h

theorem Tuple.cons {r : (x : X) → Fin s → Fin (n x)} {i : (x : X) → Fin (n x)}
    (hr : Tuple E r) (hi : N E (fun x => (i x).val)) :
    Tuple E (fun x => Fin.cons (i x) (r x)) := by
  intro j
  cases j using Fin.cases with
  | zero => simpa only [Fin.cons_zero] using hi
  | succ k => simpa only [Fin.cons_succ] using hr k

theorem buildCube (hn : N E n)
    (hf : ∀ {Y : Type} {σ : Y → X} {D : Env Ω (χ ∘ σ)}, From E σ D →
      ∀ r : (y : Y) → Fin s → Fin (n (σ y)), Tuple D r →
      P D (fun y => f (σ y) (r y))) :
    P E (fun x => cube (n x) s (f x)) := by
  induction s generalizing X with
  | zero => exact hf (From.refl E) (fun _ => Fin.elim0) (fun j => Fin.elim0 j)
  | succ s ih =>
    simp only [cube]
    apply P.vec hn
    intro Y σ D e i hi
    apply ih (hn.comp e)
    intro Z τ U g r hr
    exact hf (e.trans g) _ (hr.cons (i := fun z => i (τ z)) (hi.comp g))

theorem readCube (hf : P E (fun x => cube (n x) s (f x)))
    {r : (x : X) → Fin s → Fin (n x)} (hr : Tuple E r) :
    P E (fun x => f x (r x)) := by
  induction s with
  | zero =>
    exact hf.congr fun x => congrArg (f x) (funext fun j => Fin.elim0 j)
  | succ s ih =>
    simp only [cube] at hf
    have h := hf.get (i := fun x => r x 0) (hr 0)
    have hh := ih h (r := fun x i => r x i.succ) (fun i => hr i.succ)
    exact hh.congr fun x => congrArg (f x) (funext fun i => by
      cases i using Fin.cases <;> simp)

end UCost.Sparse

end

/-!
Uniform construction of the sparse layout from independent access
to its coefficients. No operation enumerates the full monomial box.
-/

noncomputable section
namespace UCost.Sparse
variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} {E : Env Ω χ}
    {σ : Y → X} {D : Env Ω (χ ∘ σ)} {s d : ℕ} {n p : X → ℕ}

theorem RowAt.comp {a : (x : X) → Row s d (n x)}
    (ha : RowAt E a) (e : From E σ D) :
    RowAt D (fun y => a (σ y)) := fun g => ha (e.trans g)

theorem RowAt.apply {a : (x : X) → Row s d (n x)}
    (ha : RowAt E a) {i : (x : X) → Fin (n x)} (hi : N E (fun x => (i x).val)) :
    N E (fun x => ((a x).val (i x)).val) := ha (From.refl E) i hi

private theorem sumFixed {I : Type} (S : Finset I) {f : X → I → ℕ}
    (h : ∀ i, N E (fun x => f x i)) : N E (fun x => ∑ i ∈ S, f x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (N.const 0 (E := E))
  | @insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem decode_cost {r : (x : X) → Fin s → Fin (n x + 1)}
    {v : X → Fin s → Fin (d + 1)} (hr : Tuple E r) (hv : Tuple E v) :
    RowAt E (fun x => decode (r x) (v x)) := by
  intro Y σ D e i hi
  change N D fun y => min d (∑ j, if r (σ y) j = (i y).succ then (v (σ y) j).val else 0)
  apply (N.const d).min
  apply sumFixed
  intro j
  apply N.branch _ ((hv j).comp e) (N.const 0)
  exact (((hr j).comp e).eq (hi.add (.const 1))).congr fun y =>
    ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩

variable [Work Ω]

def Answers (E : Env Ω χ) (B : (x : X) → Space s d (n x) (p x) (Ω.k (χ x))) :=
  ∀ {Y : Type} {σ : Y → X} {D : Env Ω (χ ∘ σ)}, From E σ D →
    ∀ (i : (y : Y) → Fin (p (σ y))), N D (fun y => (i y).val) →
    ∀ (a : (y : Y) → Row s d (n (σ y))), RowAt D a →
      P D (fun y => enc (Ω.H (χ (σ y))) (B (σ y) (i y) (a y)))

variable {B : (x : X) → Space s d (n x) (p x) (Ω.k (χ x))}

theorem build (hn : N E n) (hp : N E p) (h : Answers E B) :
    P E (fun x => pack (enc (Ω.H (χ x))) (B x)) := by
  unfold pack
  apply buildCube (hn.add (.const 1))
  intro Y σ D e r hr
  apply buildCube (N.const (d+1))
  intro Z τ U g v hv
  apply P.vec (hp.comp (e.trans g))
  intro R ρ W l i hi
  exact h ((e.trans g).trans l) i hi _ (decode_cost (hr.comp (g.trans l)) (hv.comp l))

theorem lookup (h : P E (fun x => pack (enc (Ω.H (χ x))) (B x)))
    {i : (x : X) → Fin (p x)} (hi : N E (fun x => (i x).val))
    {a : (x : X) → Row s d (n x)}
    (hr : Tuple E (fun x => labels (a x))) (hv : Tuple E (fun x => powers (a x))) :
    P E (fun x => enc (Ω.H (χ x)) (B x (i x) (a x))) := by
  unfold pack at h
  have ht := (readCube (readCube h hr) hv).get (i := i) hi
  exact ht.congr fun x => by rw [decode_address]

end UCost.Sparse

end

/-! Enumerate and select tuples of fixed width and variable alphabet. -/

noncomputable section
namespace UCost.Sparse

variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} {E : Env Ω χ} {s : ℕ}
    {n : X → ℕ} {p : (x : X) → (Fin s → Fin (n x)) → Prop}

theorem Tuple.injCost {t : (x : X) → Fin s → Fin (n x)} (ht : Tuple E t) :
    B E (fun x => Function.Injective (t x)) := by
  have h : B E (fun x => ∀ i j, (t x i).val = (t x j).val → i = j) :=
    B.all_const fun i => B.all_const fun j => ((ht i).eq (ht j)).imp (.const _)
  exact h.congr fun x => ⟨fun h _ _ e => h _ _ (congrArg Fin.val e),
    fun h _ _ e => h (Fin.ext e)⟩

theorem tuplesExist (hn : N E n)
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ r : (y : Y) → Fin s → Fin (n (φ y)), Tuple D r →
        B D (fun y => p (φ y) (r y))) :
    B E (fun x => ∃ r, p x r) := by
  induction s generalizing X with
  | zero =>
    exact (h (From.refl E) (fun _ => Fin.elim0) (fun i => Fin.elim0 i)).congr fun x =>
      ⟨fun h => ⟨_,h⟩,fun ⟨r,hr⟩ => Subsingleton.elim r Fin.elim0 ▸ hr⟩
  | succ s ih =>
    have he (x : X) : (∃ a t, p x (Fin.cons a t)) ↔ ∃ r, p x r := by
      constructor
      · rintro ⟨a,t,ht⟩
        exact ⟨_,ht⟩
      · rintro ⟨r,hr⟩
        exact ⟨r 0,Fin.tail r,by simpa only [Fin.cons_self_tail] using hr⟩
    apply B.congr _ he
    apply B.ex hn
    intro Y φ D e i hi
    apply ih (hn.comp e)
    intro Z τ U g t ht
    exact h (e.trans g) _ (ht.cons (i := fun z => i (τ z)) (hi.comp g))

theorem tuplesAll (hn : N E n)
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ r : (y : Y) → Fin s → Fin (n (φ y)), Tuple D r →
        B D (fun y => p (φ y) (r y))) :
    B E (fun x => ∀ r, p x r) :=
  (tuplesExist hn (p := fun x r => ¬p x r) (fun g r hr => (h g r hr).not)).not.congr
    fun _ => by simp

theorem tupleSelect (hn : N E n)
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ r : (y : Y) → Fin s → Fin (n (φ y)), Tuple D r →
        B D (fun y => p (φ y) (r y)))
    (hex : ∀ x, ∃ t, p x t) :
    ∃ t : (x : X) → Fin s → Fin (n x), Tuple E t ∧ ∀ x, p x (t x) := by
  induction s generalizing X with
  | zero =>
    refine ⟨fun _ => Fin.elim0,fun i => Fin.elim0 i,?_⟩
    intro x
    obtain ⟨t,ht⟩ := hex x
    exact (congrArg (p x) (Subsingleton.elim t _)).mp ht
  | succ s ih =>
    let q (x : X) (a : Fin (n x)) := ∃ t, p x (Fin.cons a t)
    have he : ∀ x, ∃ a, q x a := by
      intro x
      obtain ⟨r,hr⟩ := hex x
      exact ⟨r 0,Fin.tail r,by simpa only [Fin.cons_self_tail] using hr⟩
    obtain ⟨i,hi,ho⟩ := N.select hn (p := q) (fun g i hi =>
      tuplesExist (hn.comp g) (fun e t ht => h (g.trans e) _
        (ht.cons (i := fun z => i _) (hi.comp e)))) he
    obtain ⟨t,ht,hr⟩ := ih hn (p := fun x r => p x (Fin.cons (i x) r))
      (fun g t ht => h g _ (ht.cons (i := fun y => i _) (hi.comp g))) ho
    exact ⟨_,ht.cons (i := i) hi,hr⟩

end UCost.Sparse

end

/-! A layout for the local line. Its width depends only on the fixed rank. -/

noncomputable section
namespace UCost.Sparse

open WSlope
export Cost.Sparse (static static_bits line line_bits)
variable {Ω : Spec} {X Y I σ : Type} {χ : X → Ω.I} {E : Env Ω χ}
    {φ : Y → X} {D : Env Ω (χ ∘ φ)} {s d : ℕ} {n p b : X → ℕ}

section Fixed
variable [Fintype I]

theorem buildStatic {f : (x : X) → I → Val (Ω.K (χ x))} (h : ∀ i, P E (fun x => f x i)) :
    P E (fun x => static (f x)) := by
  unfold static
  apply P.vec (N.const _)
  intro Y φ D e i hi
  apply fixed_cases (p := fun j y => (i y).val = j) (I := Fin (Fintype.card I))
  · intro j
    exact hi.eq (.const j.val)
  · intro y
    exact ⟨i y,rfl⟩
  · intro j Z τ U g hg
    apply ((h ((Fintype.equivFin I).symm j)).comp (e.trans g)).congr
    intro z
    rw [Fin.ext (hg z)]

theorem readStatic {f : (x : X) → I → Val (Ω.K (χ x))} (h : P E (fun x => static (f x))) (j : I) :
    P E (fun x => f x j) := by
  unfold static at h
  apply (h.get (i := fun _ => Fintype.equivFin I j) (N.const _)).congr
  intro x
  rw [Equiv.symm_apply_apply]

end Fixed

variable [Fintype σ]

variable [Work Ω]
variable {V : (x : X) → Table (p x) d (σ → Ω.k (χ x))}

theorem buildLine (hp : N E p)
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ (i : (y : Y) → Fin (p (φ y))), N D (fun y => (i y).val) →
      ∀ j a, P D (fun y => enc (Ω.H (χ (φ y))) (V (φ y) (i y,j) a))) :
    P E (fun x => line (Ω.H (χ x)) (V x)) := by
  unfold line
  apply P.vec hp
  intro Y φ D e i hi
  exact buildStatic fun a => h e i hi a.1 a.2

theorem readLine (h : P E (fun x => line (Ω.H (χ x)) (V x))) {i : (x : X) → Fin (p x)}
    (hi : N E (fun x => (i x).val)) (j : Fin d) (a : σ) :
    P E (fun x => enc (Ω.H (χ x)) (V x (i x,j) a)) := by
  unfold line at h
  exact readStatic (h.get (i := i) hi) (j,a)

end UCost.Sparse

end

/-! Fixed-width injections and selection of a covering block. -/

noncomputable section
namespace UCost.Sparse
open WSlope.Global

variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} {E : Env Ω χ}
  {φ : Y → X} {D : Env Ω (χ ∘ φ)} {n : X → ℕ} {s d : ℕ}
  {p : (x : X) → Block s (Fin (n x)) → Prop}

def Frame (E : Env Ω χ) (e : (x : X) → Block s (Fin (n x))) :=
  ∀ j, N E (fun x => (e x j).val)

theorem Frame.comp {e : (x : X) → Block s (Fin (n x))}
    (h : Frame E e) (g : From E φ D) : Frame D (fun y => e (φ y)) :=
  fun i => (h i).comp g

theorem framesAll (hn : N E n)
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ e : (y : Y) → Block s (Fin (n (φ y))), Frame D e →
        B D (fun y => p (φ y) (e y))) :
    B E (fun x => ∀ e, p x e) := by
  have hh : B E (fun x => ∀ t : Fin s → Fin (n x),
      ∀ ht : Function.Injective t, p x ⟨t,ht⟩) := by
    apply tuplesAll hn
    intro Y φ D g t ht
    apply B.split ht.injCost
    · intro Z τ U a ha
      have he := h (g.trans a) (fun z => ⟨t (τ z),ha z⟩) (ht.comp a)
      exact he.congr fun z => ⟨fun he _ => he,fun he => he (ha z)⟩
    · intro Z τ U a ha
      exact (B.const True).congr fun z => ⟨fun _ hi => False.elim (ha z hi),fun _ => trivial⟩
  exact hh.congr fun _ => ⟨fun h e => h e e.injective,fun h t i => h ⟨t,i⟩⟩

theorem frameSelect (hn : N E n)
    (h : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
      ∀ e : (y : Y) → Block s (Fin (n (φ y))), Frame D e →
        B D (fun y => p (φ y) (e y)))
    (hex : ∀ x, ∃ e, p x e) :
    ∃ e : (x : X) → Block s (Fin (n x)), Frame E e ∧ ∀ x, p x (e x) := by
  let q (x : X) (t : Fin s → Fin (n x)) := ∃ ht : Function.Injective t, p x ⟨t,ht⟩
  have he (x : X) : ∃ t, q x t := by
    obtain ⟨e,h⟩ := hex x
    exact ⟨e,e.injective,h⟩
  obtain ⟨t,ht,hq⟩ := tupleSelect hn (p := q) (by
    intro Y φ D g t ht
    apply B.split ht.injCost
    · intro Z τ U a ha
      have hh := h (g.trans a) (fun z => ⟨t (τ z),ha z⟩) (ht.comp a)
      exact hh.congr fun z => ⟨fun he => ⟨ha z,he⟩,fun ⟨_,he⟩ => he⟩
    · intro Z τ U a ha
      exact (B.const False).congr fun z =>
        ⟨False.elim,fun ⟨hi,_⟩ => ha z hi⟩) he
  choose hi hh using hq
  exact ⟨fun x => ⟨t x,hi x⟩,ht,hh⟩

variable {a : (x : X) → Row s d (n x)} {j : (x : X) → Fin (n x)}

theorem Frame.contains {e : (x : X) → Block s (Fin (n x))}
    (he : Frame E e) (hj : N E (fun x => (j x).val)) :
    B E (fun x => j x ∈ Set.range (e x)) := by
  apply B.ex_const (p := fun x i => e x i = j x)
  intro i
  exact ((he i).eq hj).congr fun _ => Fin.ext_iff.symm

theorem cover (hn : N E n) (ha : RowAt E a) (hj : N E (fun x => (j x).val))
    (hs : ∀ x, s < n x) :
    ∃ e : (x : X) → Block s (Fin (n x)), Frame E e ∧ ∀ x, Covers (e x) (j x) (a x) := by
  apply frameSelect hn (p := fun x e => Covers e (j x) (a x))
  · intro Y φ D g e he
    apply (he.contains (j := fun y => j (φ y)) (hj.comp g)).not.and
    apply B.all (hn.comp g)
    intro Z τ U l i hi
    have h₁ : B U (fun z => i z ≠ j (φ (τ z))) :=
      (hi.ne (hj.comp (g.trans l))).congr fun _ => not_congr Fin.ext_iff.symm
    have h₂ : B U (fun z => (a (φ (τ z))).val (i z) ≠ 0) :=
      ((ha (g.trans l) i hi).ne (.const 0)).congr fun _ => not_congr Fin.val_eq_zero_iff
    exact h₁.imp (h₂.imp ((he.comp l).contains (j := i) hi))
  · intro x
    exact exists_cover (by rw [Fintype.card_fin]; exact hs x) (j x) (a x)

end UCost.Sparse

end

/-! Charge every lookup, including computation of the sparse address. -/

noncomputable section
namespace UCost.Sparse
variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} {E : Env Ω χ}
    {σ : Y → X} {D : Env Ω (χ ∘ σ)} {s d : ℕ} {n p : X → ℕ}
    {a : (x : X) → Row s d (n x)}

theorem RowAt.indexCost (ha : RowAt E a) (hn : N E n)
    {j : (x : X) → Fin (n x)} (hj : N E (fun x => (j x).val)) :
    N E (fun x => index (a x) (j x)) := by
  simp only [index_eq]
  apply N.sum hn
  intro Y σ D e i hi
  apply N.branch _ (.const 1) (.const 0)
  exact (((ha e i hi).ne (.const 0)).and (hi.lt (hj.comp e))).congr fun y => by
    simp only [ne_eq, Fin.val_eq_zero_iff]; rfl

theorem RowAt.slotCost (ha : RowAt E a) (hn : N E n) (r : Fin s)
    {j : (x : X) → Fin (n x)} (hj : N E (fun x => (j x).val)) :
    B E (fun x => atSlot (a x) r (j x)) := by
  have hnz := (ha.apply (i := j) hj).ne (.const 0)
  exact (hnz.and ((ha.indexCost hn (j := j) hj).eq (.const r.val))).congr fun x => by
    simp only [atSlot,ne_eq,Fin.val_eq_zero_iff]

theorem RowAt.labelsCost (ha : RowAt E a) (hn : N E n) :
    Tuple E (fun x => labels (a x)) := by
  intro r
  simp only [labels,field]
  apply N.sum hn
  intro Y σ D e i hi
  exact N.branch (RowAt.slotCost (ha.comp e) (hn.comp e) r (j := i) hi)
    (hi.add (.const 1)) (.const 0)

theorem RowAt.powersCost (ha : RowAt E a) (hn : N E n) :
    Tuple E (fun x => powers (a x)) := by
  intro r
  simp only [powers,field]
  apply N.sum hn
  intro Y σ D e i hi
  exact N.branch (RowAt.slotCost (ha.comp e) (hn.comp e) r (j := i) hi)
    (ha e i hi) (.const 0)

variable [Work Ω] {V : (x : X) → Space s d (n x) (p x) (Ω.k (χ x))}

theorem access (hn : N E n) (h : P E (fun x => pack (enc (Ω.H (χ x))) (V x))) :
    Answers E V := by
  intro Y σ D e i hi r hr
  exact lookup (h.comp e) (i := i) hi (a := r) (hr.labelsCost (hn.comp e))
    (hr.powersCost (hn.comp e))

def Data (E : Env Ω χ) (M : (x : X) → Space s d (n x) (p x) (Ω.k (χ x))) :=
  ∀ {Y : Type} {σ : Y → X} {D : Env Ω (χ ∘ σ)}, From E σ D →
    ∀ (i : (y : Y) → Fin (p (σ y))), N D (fun y => (i y).val) →
    ∀ (a : (y : Y) → Row s d (n (σ y))), RowAt D a →
      F D (fun y => M (σ y) (i y) (a y))

theorem Data.pack (h : Data E V) (hn : N E n) (hp : N E p) :
    P E (fun x => Sparse.pack (enc (Ω.H (χ x))) (V x)) :=
  build hn hp (fun e i hi r hr => (h e i hi r hr).code)

theorem data_of_pack (hn : N E n) (h : P E (fun x => pack (enc (Ω.H (χ x))) (V x)))
    {b : X → ℕ} (hb : Bits E b) (hh : ∀ x i a, hgt (Ω.H (χ x)) (V x i a) ≤ b x) :
    Data E V := fun e i hi r hr =>
  ⟨access hn h e i hi r hr,(hb.comp e).mono fun _ => hh _ _ _⟩

end UCost.Sparse

end

/-! A costed priority pass with a fixed invertible minor. -/
noncomputable section
namespace UCost.Local
open WSlope WSlope.LocalEval
open scoped Matrix

variable {Ω : Spec} {X Y σ ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)} {p r b : X → ℕ} {d ℓ : ℕ}

omit [Work Ω] in
theorem priorityCost (hp : N E p) {i : (x : X) → Fin (p x)}
    (hi : N E (fun x => (i x).val)) (j : Fin d) :
    N E (fun x => priority (i x,j)) := by
  simp only [priority_eq]
  apply N.sum hp
  intro Y φ D e a ha
  apply N.sum_const
  intro t
  let h₁ := ((hp.comp e).sub (hi.comp e)).mul (.const (t.val+1))
  let h₂ := ((hp.comp e).sub ha).mul (.const (j.val+1))
  exact N.branch ((h₁.lt h₂).or ((h₁.eq h₂).and (B.const (t.val+1 < j.val+1))))
    (.const 1) (.const 0)

variable {S : (x : X) → Slice (p x) σ (Ω.k (χ x))} {f : (v : Ω.I) → ι → Test σ (Ω.k v)}
    {e : X → ι → ℕ} {V : (x : X) → Table (p x) d (σ → Ω.k (χ x))}
    {known : σ → Prop}

structure Visible (E : Env Ω χ) (known : σ → Prop)
    (V : (x : X) → Table (p x) d (σ → Ω.k (χ x))) : Prop where
  read : ∀ {Y : Type} {φ : Y → X} {D : Env Ω (χ ∘ φ)}, From E φ D →
    ∀ i : (y : Y) → Fin (p (φ y)), N D (fun y => (i y).val) →
    ∀ j a, known a → F D (fun y => V (φ y) (i y,j) a)

theorem Visible.comp (h : Visible E known V) (g : From E φ D) :
    Visible D known (fun y => V (φ y)) := ⟨fun t => h.read (g.trans t)⟩

variable [DecidablePred known]

theorem Visible.start (h : Visible E known V) :
    Cells E (fun x => partialTable known (V x) 0) := by
  constructor
  intro Y φ D g i hi j a
  by_cases h' : known a
  · simpa only [partialTable,if_pos (Or.inl h')] using h.read g i hi j a h'
  · simp only [partialTable, h',false_or,not_lt_zero',if_false]
    exact F.zero

variable [Fintype σ]

theorem Cells.pack (h : Cells E V) (hp : N E p) :
    P E (fun x => Sparse.line (Ω.H (χ x)) (V x)) :=
  Sparse.buildLine hp (fun e i hi j a => (h.read e i hi j a).code)

theorem cells_of_pack (h : P E (fun x => Sparse.line (Ω.H (χ x)) (V x)))
    (hb : Bits E b) (hh : ∀ x i a, hgt (Ω.H (χ x)) (V x i a) ≤ b x) : Cells E V := by
  constructor
  intro Y φ D g i hi j a
  exact ⟨Sparse.readLine (h.comp g) (i := i) hi j a, (hb.comp g).mono fun _ => hh _ _ _⟩

variable [DecidableEq σ]

theorem restoreCost (hp : N E p) (hs : Center E S) (hv : Cells E V)
    (hf : ∀ i, Law E (fun v => f v i)) (he : ∀ i, N E (fun x => e x i)) (q : Choice known ι ℓ)
    {i : (x : X) → Fin (p x)} (hi : N E (fun x => (i x).val)) (j : Fin d) (a : σ) :
    F E (fun x => restore (S x) (V x) (i x,j) (f (χ x)) (e x) q a) := by
  apply (hv.read (From.refl E) i hi j a).sub
  by_cases ha : known a
  · simp only [fromMissing,dif_pos ha]
    exact F.zero
  · simp only [fromMissing,dif_neg ha]
    apply solveFixed (jacCost hp hs hf he q)
    intro l
    exact rightCost hp hs hv (hf _) (he _) (i := i) hi j _

theorem fillCost (hp : N E p) (hs : Center E S)
    (hf : ∀ i, Law E (fun v => f v i)) (he : ∀ i, N E (fun x => e x i))
    (q : Choice known ι ℓ)
    (hl : ∀ x, RawLower (S x) (V x) (fun _ => 0) (f (χ x)) (e x))
    (hq : ∀ x, (jac (S x) (f (χ x)) (e x) q).det ≠ 0)
    (hr : N E r) (hv : Cells E (fun x => partialTable known (V x) (r x))) :
    Cells E (fun x => partialTable known (V x) (r x + 1)) := by
  constructor
  intro Y φ D g i hi j a
  have h := (priorityCost (hp.comp g) (i := i) hi j).eq (hr.comp g)
  have ht := restoreCost (hp.comp g) (hs.comp g) (hv.comp g)
    (fun u => (hf u).comp g) (fun u => (he u).comp g) q (i := i) hi j a
  apply (F.branch h ht (hv.read g i hi j a)).congr
  intro y
  rw [partial_step q (hl (φ y)) (hq (φ y))]
  split <;> rfl

end UCost.Local

end

/-! Sparse access for each input of a local line inversion. -/

noncomputable section
namespace UCost.Sparse
open WSlope WSlope.Global
variable {Ω : Spec} {X Y : Type} {χ : X → Ω.I} {E : Env Ω χ}
    {s d : ℕ} {n p : X → ℕ} {a : (x : X) → Row s d (n x)}
    {j : (x : X) → Fin (n x)} {e : (x : X) → Block s (Fin (n x))}

theorem insert_eq {m : ℕ} (t : Block s (Fin m)) (u : Local s d) (i : Fin m) :
    (insertLocal t u i).val = ∑ l, if t l = i then (u l).val else 0 := by
  by_cases h : i ∈ Set.range t
  · obtain ⟨r,rfl⟩ := h
    rw [insertLocal_apply,Fintype.sum_eq_single r,if_pos rfl]
    exact fun l hl => if_neg (t.injective.ne hl)
  · rw [insertLocal_zero _ _ h, Finset.sum_eq_zero]
    · rfl
    · exact fun l _ => if_neg (fun h' => h ⟨l,h'⟩)

theorem Frame.stored (he : Frame E e) (u : Local s d) :
    RowAt E (fun x => storedIndex (e x) u) := by
  intro Y φ D g i hi
  change N D (fun y => (insertLocal (e (φ y)) u (i y)).val)
  simp only [insert_eq]
  apply N.sum_const
  intro l
  apply N.branch _ (.const (u l).val) (.const 0)
  exact (((he l).comp g).eq hi).congr fun _ => Fin.ext_iff.symm

theorem RowAt.modify (ha : RowAt E a) (hj : N E (fun x => (j x).val))
    (v : Fin (d+1))
    (h : ∀ x, (supp (Function.update (a x).val (j x) v)).card ≤ s) :
    RowAt E (fun x => (⟨Function.update (a x).val (j x) v, h x⟩ : Row s d (n x))) := by
  intro Y φ D g i hi
  have he := hi.eq (hj.comp g)
  apply (N.branch he (N.const v.val) (ha g i hi)).congr
  intro y
  change (if (i y).val = (j (φ y)).val then v.val else ((a (φ y)).val (i y)).val) =
    (Function.update (a (φ y)).val (j (φ y)) v (i y)).val
  by_cases hh : i y = j (φ y)
  · rw [hh, if_pos rfl, Function.update_self]
  · rw [Function.update_of_ne hh, if_neg (Fin.val_ne_of_ne hh)]

theorem Frame.proper (he : Frame E e) (hj : N E (fun x => (j x).val))
    (v : Fin (d+1)) (u : {w : Local s d // Known s d w}) :
    RowAt E (fun x => properIndex (e x) (j x) v u) :=
  RowAt.modify (a := fun x => storedIndex (e x) u.val) (he.stored u.val) (j := j) hj v
    (fun x => (properIndex (e x) (j x) v u).property)

theorem Frame.localTest (he : Frame E e) (ha : RowAt E a) (u : Local s d) :
    B E (fun x => (a x).val ∘ e x = u) := by
  have hh : B E (fun x => ∀ l, ((a x).val (e x l)).val = (u l).val) :=
    B.all_const fun l => (ha.apply (i := fun x => e x l) (he l)).eq (.const _)
  exact hh.congr fun _ => ⟨fun h => funext fun l => Fin.ext (h l),
    fun h l => congrArg Fin.val (congrFun h l)⟩

variable [Work Ω] {V : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))}

theorem Frame.center (he : Frame E e) (hv : Data E (fun x => observe s (V x))) :
    UCost.Local.Center E (fun x => centerPart (e x) (observe s (V x))) :=
  ⟨fun g i hi u => hv g i hi _ ((he.comp g).stored u)⟩

theorem Frame.visible (he : Frame E e) (hv : Data E (fun x => observe s (V x)))
    (hj : N E (fun x => (j x).val)) :
    UCost.Local.Visible E (Known s d) (fun x => positivePart (j x) (e x) (V x)) := by
  constructor
  intro Y φ D g i hi t u hu
  exact hv g i hi (fun y => properIndex (e (φ y)) (j (φ y)) t.succ ⟨u,hu⟩)
    ((he.comp g).proper (j := fun y => j (φ y))
    (hj.comp g) t.succ ⟨u,hu⟩)

end UCost.Sparse

end

/-!
Costed reconstruction of a local line, from scalar inputs only. The true
table supplies the mathematical invariant and a height bound. The code
starts from the visible cells, computes a fixed successful minor by finite
search, and repeatedly overwrites the current priority class.
-/

noncomputable section
namespace UCost.Local
open WSlope WSlope.LocalEval

variable {Ω : Spec} {X σ ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {p b : X → ℕ} {d ℓ : ℕ}
    {S : (x : X) → Slice (p x) σ (Ω.k (χ x))} {f : (v : Ω.I) → ι → Test σ (Ω.k v)}
    {e : X → ι → ℕ} {V : (x : X) → Table (p x) d (σ → Ω.k (χ x))}
    {known : σ → Prop} [DecidablePred known]

theorem height_partial (hh : ∀ x i a, hgt (Ω.H (χ x)) (V x i a) ≤ b x)
    (x : X) (r : ℕ) (i : Pos (p x) d) (a : σ) :
    hgt (Ω.H (χ x)) (partialTable known (V x) r i a) ≤ max (b x) 2 := by
  unfold partialTable
  split
  · exact (hh x i a).trans (le_max_left _ _)
  · exact (hgt_zero (Ω.H (χ x)) (Ω.k (χ x))).trans (le_max_right _ _)

variable [Fintype σ] [DecidableEq σ]

theorem fixedRestore (hp : N E p) (hs : Center E S) (hv : Visible E known V)
    (hf : ∀ i, Law E (fun v => f v i)) (he : ∀ i, N E (fun x => e x i))
    (hl : ∀ x, RawLower (S x) (V x) (fun _ => 0) (f (χ x)) (e x))
    (hb : Bits E b) (hh : ∀ x i a, hgt (Ω.H (χ x)) (V x i a) ≤ b x)
    (q : Choice known ι ℓ) (hq : ∀ x, (jac (S x) (f (χ x)) (e x) q).det ≠ 0) :
    P E (fun x => Sparse.line (Ω.H (χ x)) (V x)) := by
  have h : P E (fun x => Sparse.line (Ω.H (χ x)) (partialTable known (V x) (p x * d))) := by
    apply P.loop (hp.mul (.const d))
      (a := fun x r => Sparse.line (Ω.H (χ x)) (partialTable known (V x) r))
      (hv.start.pack hp)
    · intro Y φ D g r hr _ h
      have hc := cells_of_pack h ((hb.max (.const 2)).comp g)
        (fun y => height_partial (known := known) hh (φ y) (r y))
      exact (fillCost (hp.comp g) (hs.comp g)
        (fun i => (hf i).comp g) (fun i => (he i).comp g) q
        (fun y => hl (φ y)) (fun y => hq (φ y)) hr hc).pack (hp.comp g)
    · refine ⟨_,hp.small.bits.nb.max
        ((Bits.const (nb (Fintype.card (Fin d × σ)))).max (hb.max (.const 2))),?_⟩
      intro x r _
      exact Sparse.line_bits (height_partial hh x r)
  exact h.congr fun x => by rw [partial_end]

variable [Fintype ι] [DecidableEq ι]

theorem restoreLine (hp : N E p) (hs : Center E S) (hv : Visible E known V)
    (hf : Rules E f ℓ) (he : ∀ i, N E (fun x => e x i))
    (hl : ∀ x, RawLower (S x) (V x) (fun _ => 0) (f (χ x)) (e x))
    (hb : Bits E b) (hh : ∀ x i a, hgt (Ω.H (χ x)) (V x i a) ≤ b x)
    (hg : ∀ x, Good known (knownReduced (S x) (f (χ x)) (e x))) :
    Cells E V := by
  apply cells_of_pack _ hb hh
  apply Sparse.fixed_cases
    (p := fun (q : Choice known ι ℓ) x => (jac (S x) (f (χ x)) (e x) q).det ≠ 0)
    (eligibleCost hp hs hf.law he) (fun x => (passes_iff (hf.degree _)).mpr (hg x))
  intro q Y φ D g hq
  exact fixedRestore (hp.comp g) (hs.comp g) (hv.comp g) (hf.comp g).law
    (fun i => (he i).comp g) (fun y => hl (φ y))
    (hb.comp g) (fun y => hh (φ y)) q hq

end UCost.Local

end

/-! The publicly observable data used during a sweep. -/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {Ω : Spec} {X Y ι : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {φ : Y → X} {D : Env Ω (χ ∘ φ)}
    {n p : X → ℕ} {s d : ℕ}
    {sys : (x : X) → System s d ι (Ω.k (χ x))} {A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))}

/-- The tests and group indices are fixed across input sizes.
The order cutoff is a runtime number. -/
structure Device [Fintype ι] (E : Env Ω χ) (sys : (x : X) → System s d ι (Ω.k (χ x)))
    (A : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))) : Prop where
  labels : N E n
  precision : N E p
  bound : N E (fun x => (sys x).bound)
  stable : ∃ f pool ℓ, (∀ x, (sys x).tests = f (χ x)) ∧ (∀ x, (sys x).peers = pool) ∧
    Rules E f ℓ ∧ ∀ v, testDegree (f v) = ℓ
  saved : Sparse.Data E (fun x => observe s (A x))
  cert : ∀ x, s < n x → Certified (sys x) (A x)

variable [Fintype ι]

theorem Device.comp (h : Device E sys A) (g : From E φ D) :
    Device D (fun y => sys (φ y)) (fun y => A (φ y)) := by
  obtain ⟨f,q,ℓ,hf,hq,hc,hd⟩ := h.stable
  exact ⟨h.labels.comp g,h.precision.comp g,h.bound.comp g,
    ⟨f,q,ℓ,fun _ => hf _,fun _ => hq _,hc.comp g,hd⟩,
    (fun e => h.saved (g.trans e)),fun _ => h.cert _⟩

theorem Device.sampleCount (h : Device E sys A) :
    N E (fun x => samples (n x) (sys x)) := by
  obtain ⟨f,_,ℓ,hf,_,_,hd⟩ := h.stable
  let m := h.labels
  have hc := (m.pow s).mul ((N.const (Fintype.card (Missing (Known s d)))).mul
    ((N.const ℓ).mul (m.mul (.const d))))
  exact (((m.mul hc).add (m.mul (.const d))).add (.const 1)).congr
    fun x => by rw [samples,allowance,hf,hd]

variable [∀ v, DecidableEq (Ω.k v)] {e : (x : X) → Block s (Fin (n x))}
    {v : (x : X) → Fin (n x) → Ω.k (χ x)}

theorem Device.order (h : Device E sys A) (he : Sparse.Frame E e) (i : ι) :
    N E (fun x => orders (sys x) (A x) (e x) i) := by
  obtain ⟨f,q,ℓ,hf,hq,rules,_⟩ := h.stable
  apply (orderCost h.precision (he.center h.saved) rules q h.bound i).congr
  intro x
  rw [orders,hf,hq]

variable [DecidableEq ι]

theorem Device.test (h : Device E sys A)
    (hv : Sparse.Data E (fun x => observe s (moved (A x) (v x)))) :
    B E (fun x => Works (sys x) (A x) (v x)) := by
  obtain ⟨f,_,ℓ,hf,_,rules,_⟩ := h.stable
  simp only [Works,Fintype.card_fin]
  apply ((N.const s).lt h.labels).imp
  apply Sparse.framesAll h.labels
  intro Y φ D g e he
  have ht := goodCost (Known s d) (h.precision.comp g)
    (he.center (V := fun y => moved (A (φ y)) (v (φ y))) (fun a => hv (g.trans a))) (rules.comp g) ((h.comp g).order he)
  exact ht.congr fun y => by rw [hf]; rfl

theorem Device.recover (h : Device E sys A)
    (hv : Sparse.Data E (fun x => observe s (moved (A x) (v x))))
    (hs : ∀ x, s < n x) (hg : ∀ x, Works (sys x) (A x) (v x))
    {b : X → ℕ} (hb : Bits E b)
    (hh : ∀ x i a, hgt (Ω.H (χ x)) (moved (A x) (v x) i a) ≤ b x)
    (he : Sparse.Frame E e) (j : (x : X) → Fin (n x))
    (hj : N E (fun x => (j x).val)) (ho : ∀ x, j x ∉ Set.range (e x)) :
    Cells E (fun x => positivePart (j x) (e x) (moved (A x) (v x))) := by
  obtain ⟨f,_,ℓ,hf,_,rules,_⟩ := h.stable
  apply restoreLine h.precision (he.center (V := fun x => moved (A x) (v x)) hv)
    (he.visible (V := fun x => moved (A x) (v x)) hv (j := j) hj) rules
    (h.order he) _ hb
  · intro x i a
    exact hh x _ _
  · intro x
    rw [← hf x]
    exact hg x (by simpa using hs x) (e x)
  · intro x
    rw [← hf x]
    exact work_lower (h.cert x (hs x)) (v x) (e x) (j x) (ho x)

end UCost.Local

end

/-! From a completed block to one coordinate update. -/
noncomputable section
namespace UCost.Local
open WSlope WSlope.Global WSlope.LocalEval

variable {Ω : Spec} {X : Type} {χ : X → Ω.I} [Work Ω]
    {E : Env Ω χ} {n p : X → ℕ} {s d : ℕ}

theorem pickFixed {I : Type} [Fintype I] [DecidableEq I] (a : X → I)
    {v : (x : X) → I → Ω.k (χ x)} (hv : ∀ i, F E (fun x => v x i)) (ha : ∀ i, B E (fun x => a x = i)) :
    F E (fun x => v x (a x)) := by
  apply (F.sum_const (a := fun x i => if a x = i then v x i else 0)
    (fun i => F.branch (ha i) (hv i) F.zero)).congr
  intro x
  simp

theorem factorCost {u : X → ℕ} {z : (x : X) → Ω.k (χ x)} (hu : N E u) (hz : F E z) (v : ℕ) :
    F E (fun x => factor (u x) v (z x)) := by
  unfold factor
  apply F.sum_finset
  intro a _
  exact ((hz.pow_const (v-a)).mul (F.const _)).mul
    (F.branch ((N.const a).eq hu) F.one F.zero)

variable {j : (x : X) → Fin (n x)} {i : (x : X) → Fin (p x)}
    {a : (x : X) → Sparse.Row s d (n x)}
    {M : (x : X) → Full (p x) d (Fin (n x)) (Ω.k (χ x))}

theorem rowCost {z : (x : X) → Ω.k (χ x)} (ha : Sparse.RowAt E a) (hj : N E (fun x => (j x).val))
    (hz : F E z)
    (hv : ∀ b, F E (fun x => M x (i x) (Function.update (a x).val (j x) b))) :
    F E (fun x => moved (M x) (oneCoord (j x) (z x)) (i x) (a x).val) := by
  have h := F.sum_const (a := fun x (b : Fin (d+1)) =>
    factor ((a x).val (j x)).val b.val (z x) * M x (i x) (Function.update (a x).val (j x) b))
    fun b => (factorCost (ha.apply (i := j) hj) hz b.val).mul (hv b)
  exact h.congr fun x => by rw [← row_eq, singleRow_eq]; rfl

theorem coveredCost {e : (x : X) → Block s (Fin (n x))}
    (he : Sparse.Frame E e) (ha : Sparse.RowAt E a) (hi : N E (fun x => (i x).val))
    (hc : ∀ x, Covers (e x) (j x) (a x))
    (hv : Sparse.Data E (fun x => observe s (M x)))
    (hh : Cells E (fun x => positivePart (j x) (e x) (M x))) (b : Fin (d+1)) :
    F E (fun x => M x (i x) (Function.update (a x).val (j x) b)) := by
  let col (x : X) (u : Local s d) : Ω.k (χ x) :=
    Fin.cases (centerPart (e x) (observe s (M x)) (i x) u)
      (fun l : Fin d => positivePart (j x) (e x) (M x) (i x,l) u) b
  have hs := he.center (V := M) hv
  have ht (u : Local s d) : F E (fun x => col x u) := by
    cases b using Fin.cases with
    | zero => exact hs.read (From.refl E) i hi u
    | succ l => exact hh.read (From.refl E) i hi l u
  apply (pickFixed (fun x => (a x).val ∘ e x) ht (he.localTest ha)).congr
  intro x
  exact congrFun (blockValues_eq (hc x) (i x) (M x)) b

theorem smallCost (ha : Sparse.RowAt E a)
    (hi : N E (fun x => (i x).val)) (hj : N E (fun x => (j x).val))
    (hs : ∀ x, n x ≤ s)
    (hv : Sparse.Data E (fun x => observe s (M x))) (b : Fin (d+1)) :
    F E (fun x => M x (i x) (Function.update (a x).val (j x) b)) := by
  have hc (x : X) : (supp (Function.update (a x).val (j x) b)).card ≤ s :=
    (Finset.card_le_univ _).trans (by rw [Fintype.card_fin]; exact hs x)
  exact hv (From.refl E) i hi (fun x => ⟨Function.update (a x).val (j x) b,hc x⟩)
    (Sparse.RowAt.modify (a := a) ha (j := j) hj b hc)

end UCost.Local

end
