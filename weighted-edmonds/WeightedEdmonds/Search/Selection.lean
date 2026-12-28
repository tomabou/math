import WeightedEdmonds.Search.Checks

/-!
# Packing and indexing the free-coordinate masks

Each possible tuple length gets an array indexed by its mixed-radix
code. Each entry is a Boolean vector. This encoding keeps different
occurrences of the same set of labels separate.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost WScaling.Change.Search
open scoped Classical

variable {S : Spec} {X Y : Type} {χ : X → S.I} {E : Env S χ}
    {σ : Y → X} {D : Env S (χ ∘ σ)} {n : X → ℕ} {w t L : ℕ}

theorem fixedVec {f : (x : X) → Fin t → Val (S.K (χ x))}
    (h : ∀ i, P E (fun x ↦ f x i)) :
    P E (fun x ↦ .vec t (f x)) := by
  have hS (Z₀ : Finset (Fin t)) :
      ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
        ∀ i : Y → Fin t, N D (fun y ↦ (i y).val) → (∀ y, i y ∈ Z₀) →
          P D (fun y ↦ f (σ y) (i y)) := by
    induction Z₀ using Finset.induction_on with
    | empty =>
      intro Y σ D e i _ hi
      exact (P.lit 0).congr fun y ↦ (Finset.notMem_empty _ (hi y)).elim
    | insert j S _ ih =>
      intro Y σ D e i hi hm
      apply P.split (hi.eq (.const j.val))
      · intro Z τ U g he
        exact ((h j).comp (e.trans g)).congr fun z ↦ by rw [Fin.ext (he z)]
      · intro Z τ U g he
        apply ih (e.trans g) (fun z ↦ i (τ z)) (hi.comp g)
        exact fun z ↦ (Finset.mem_insert.mp (hm (τ z))).resolve_left
          (fun h' ↦ he z (congrArg Fin.val h'))
  exact P.vec (.const t) (fun e i hi ↦ hS Finset.univ e i hi (fun _ ↦ Finset.mem_univ _))

variable {R : (x : X) → Refs (n x) L}

def ReadRefs (E : Env S χ) (R : (x : X) → Refs (n x) L) : Prop :=
  ∀ j : Fin (L+1), ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ f : (y : Y) → Fin j.val → Fin (n (σ y)), Digits D f →
      Members D (fun y ↦ R (σ y) ⟨j,f y⟩)

theorem ReadRefs.comp (h : ReadRefs E R) (e : From E σ D) :
    ReadRefs D (fun y ↦ R (σ y)) :=
  fun j {_ _ _} f ↦ h j (e.trans f)

theorem ReadRefs.pack (h : ReadRefs E R) (hn : N E n) :
    P E (fun x ↦ packRefs (S.K (χ x)) (R x)) := by
  apply fixedVec
  intro j
  apply P.vec (hn.pow j.val)
  intro Y σ D e c hc
  apply P.vec (hn.comp e)
  intro Z τ U f i hi
  exact h j e _ (N.unradix (hn.comp e) (j := c) hc) f i hi

theorem unpack_refs (h : P E (fun x ↦ packRefs (S.K (χ x)) (R x))) (hn : N E n) :
    ReadRefs E R := by
  intro j Y σ D e f hf Z τ U g i hi
  have h₁ : P D (fun y ↦ .vec ((n (σ y))^j.val) (fun c ↦ .vec (n (σ y))
      (fun i ↦ .flag (i ∈ R (σ y) ⟨j,(radix (n (σ y)) j.val).symm c⟩)))) :=
    P.get_comp (a := fun x j ↦ .vec ((n x)^j.val) (fun c ↦ .vec (n x)
      (fun i ↦ .flag (i ∈ R x ⟨j,(radix (n x) j.val).symm c⟩)))) h e (fun _ ↦ j) (.const _)
  have h₂ := h₁.get (i := fun y ↦ radix (n (σ y)) j.val (f y))
    (N.radix (hn.comp e) (f := f) hf)
  simp only [Equiv.symm_apply_apply] at h₂
  exact h₂.get_comp g i hi

structure BoundRefs (E : Env S χ) (width : ℕ) (R : (x : X) → Refs (n x) L) : Prop where
  read : ReadRefs E R
  size : ∀ x i, (R x i).card ≤ width

theorem BoundRefs.comp (h : BoundRefs E w R) (e : From E σ D) :
    BoundRefs D w (fun y ↦ R (σ y)) :=
  ⟨ReadRefs.comp h.read e,fun _ ↦ h.size _⟩

theorem BoundRefs.atSlot (h : BoundRefs E w R) (j : Fin (L+1))
    {f : (x : X) → Fin j.val → Fin (n x)} (hf : Digits E f) :
    SparseSet E w (fun x ↦ R x ⟨j,f x⟩) :=
  ⟨h.read j (.refl E) f hf,fun _ ↦ h.size _ _⟩

theorem slotEq {j j' : Fin (L+1)} {f : (x : X) → Fin j.val → Fin (n x)}
    {f' : (x : X) → Fin j'.val → Fin (n x)} (h : Digits E f) (h' : Digits E f') :
    B E (fun x ↦ (⟨j,f x⟩ : Slots (n x) L) = ⟨j',f' x⟩) := by
  by_cases he : j = j'
  · subst j'
    apply B.congr (p := fun x ↦ ∀ i, (f x i).val = (f' x i).val)
    · exact B.all_const fun i ↦ (h i).eq (h' i)
    · intro x
      simp [funext_iff,Fin.ext_iff]
  · exact (B.const False).congr (fun x ↦ ⟨False.elim,fun hj ↦ he (congrArg Sigma.fst hj)⟩)

theorem BoundRefs.update (h : BoundRefs E w R) (j : Fin (L+1))
    {f : (x : X) → Fin j.val → Fin (n x)} (hf : Digits E f)
    {A : (x : X) → Finset (Fin (n x))} (hA : SparseSet E w A) :
    BoundRefs E w (fun x ↦ Function.update (R x) ⟨j,f x⟩ (A x)) := by
  constructor
  · intro l Y σ D e i hi Z τ U g z hz
    have he := slotEq (j := l) (j' := j) hi (hf.comp e)
    apply B.split (he.comp g)
    · intro W ρ V k hk
      apply (hA.read (e.trans (g.trans k)) _ (hz.comp k)).congr
      intro u
      dsimp only
      rw [hk u,Function.update_self]
    · intro W ρ V k hk
      apply (h.read l e i hi (g.trans k) _ (hz.comp k)).congr
      intro u
      dsimp only
      rw [Function.update_of_ne (hk u)]
  · intro x i
    by_cases hi : i = ⟨j,f x⟩
    · rw [hi,Function.update_self]; exact hA.size _
    · rw [Function.update_of_ne hi]; exact h.size _ _

theorem no_refs :
    BoundRefs E w (fun _ ↦ (fun _ ↦ ∅) : (x : X) → Refs (n x) L) := by
  refine ⟨?_,fun _ _ ↦ Nat.zero_le _⟩
  intro j Y σ D e i hi Z τ U g z hz
  exact (B.const False).congr (fun _ ↦ by simp)

end UValueSearch

end

/-!
# The physical state and its representation

Only a point, an array of points and an array of membership flags are
retained between rounds. This state is over the working field itself.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost WScaling.Change.Search
open scoped Classical

variable {S : Spec} {X Y : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)}
    {n m : X → ℕ} {w t L : ℕ}
    {s : (x : X) → Board (n x) L (m x) (S.k (χ x))}
    {b : (x : X) → Fin (n x) → S.k (χ x)} {R : (x : X) → Refs (n x) L}

structure View (E : Env S χ) (w : ℕ) (s : (x : X) → Board (n x) L (m x) (S.k (χ x))) : Prop where
  anchor : Center E (fun x ↦ (s x).anchor.center)
  points : Points E (fun x ↦ (s x).points)
  refs : BoundRefs E w (fun x ↦ (s x).anchor.refs)

theorem View.comp (h : View E w s) (e : From E σ D) :
    View D w (fun y ↦ s (σ y)) :=
  ⟨(fun f ↦ h.anchor (e.trans f)),(fun f ↦ h.points (e.trans f)),h.refs.comp e⟩

theorem View.pack (h : View E w s) (hn : N E n) (hm : N E m) :
    P E (fun x ↦ packBoard (S.H (χ x)) (s x)) := by
  refine (Center.pack h.anchor hn).pair (P.pair ?_ (ReadRefs.pack h.refs.read hn))
  exact P.vec hm (fun e i hi ↦ Center.pack (h.points e i hi) (hn.comp e))

theorem fresh_view (m : X → ℕ) (hb : Center E b) (hR : BoundRefs E w R) :
    View E w (fun x ↦ fresh (m x) (b x) (R x)) :=
  ⟨hb,fun e _ _ ↦ hb.comp e,hR⟩

theorem View.edit (h : View E w s) {i : (x : X) → Fin (m x)}
    (hi : N E (fun x ↦ (i x).val)) (hb : Center E b) :
    View E w (fun x ↦ ValueSearch.edit (s x) (i x) (b x)) := by
  refine ⟨h.anchor,?_,h.refs⟩
  intro Y σ D e j hj Z τ U f z hz
  have he : B D (fun y ↦ j y = i (σ y)) :=
    (hj.eq (hi.comp e)).congr (fun _ ↦ Fin.ext_iff.symm)
  apply F.split (he.comp f)
  · intro W ρ V g hg
    apply (hb (e.trans (f.trans g)) _ (hz.comp g)).congr
    intro v
    simp only [ValueSearch.edit,hg v,Function.update_self]
  · intro W ρ V g hg
    apply (h.points e j hj (f.trans g) _ (hz.comp g)).congr
    intro v
    simp only [ValueSearch.edit,Function.update_of_ne (hg v)]

variable {top : X → ℕ}

theorem unpack_center (hp : P E (fun x ↦ packCenter (S.H (χ x)) (b x))) (ht : Bits E top)
    (hb : ∀ x i, hgt (S.H (χ x)) (b x i) ≤ top x) : Center E b := by
  intro Y σ D e i hi
  exact ⟨P.get_comp (a := fun x ↦ enc (S.H (χ x)) ∘ b x) hp e i hi,(ht.comp e).mono fun _ ↦ hb _ _⟩

theorem unpack_board (hn : N E n) (hp : P E (fun x ↦ packBoard (S.H (χ x)) (s x))) (ht : Bits E top)
    (h : ∀ x, Fits (S.H (χ x)) (s x) (top x))
    (hr : ∀ x i, ((s x).anchor.refs i).card ≤ w) : View E w s := by
  refine ⟨unpack_center hp.fst ht (fun x ↦ (h x).1),?_,
    ⟨unpack_refs hp.snd.snd hn,hr⟩⟩
  intro Y σ D e j hj
  exact unpack_center
    (P.get_comp (a := fun x ↦ packCenter (S.H (χ x)) ∘ (s x).points) hp.snd.fst e j hj)
    (ht.comp e) (fun y ↦ (h (σ y)).2 (j y))

omit [Work S] in
theorem board_bits (L : ℕ) (hn : N E n) (hm : N E m) (ht : Bits E top) :
    Bits E (fun x ↦ boardTop (n x) L (m x) (top x)) := by
  have a := hn.small.bits.nb.max ht
  have b := (Bits.const (E := E) (nb (L+1))).max
    ((((hn.add (.const 1)).pow L).small.bits.nb).max (hn.small.bits.nb.max (.const (nb 1))))
  exact a.max ((hm.small.bits.nb.max a).max b)

end UValueSearch

end

/-!
# Tests performed on one physical state

The increase check is expressed as the failure of the reverse weak
inequality. Masked tests use precisely the corresponding strict
inclusion. Neither comparison reads the potential used in the proof.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

section Runtime

variable {S : Spec} {X Y : Type} {χ : X → S.I} [Work S]
    {E : Env S χ} {σ : Y → X} {D : Env S (χ ∘ σ)}
    {n prec g m : X → ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {guard : (x : X) → Guard (n x) (S.k (χ x))} {d b width limit : ℕ} {degree : ℕ → ℕ}
    {x x' : (z : X) → Fin (n z) → S.k (χ z)}
    {y y' : (z : X) → Pool (Fin (n z)) (S.k (χ z)) (m z)}
    {R R' : (z : X) → Refs (n z) limit}
    {s : (z : X) → Board (n z) limit (m z) (S.k (χ z))}

structure Runtime (E : Env S χ) (d b limit : ℕ) (degree : ℕ → ℕ)
    (q : (x : X) → Family (n x) (prec x) (S.k (χ x)))
    (guard : (x : X) → Guard (n x) (S.k (χ x))) (g m : X → ℕ) : Prop where
  measure : Measure E d q g
  copies : N E m
  standard : ∀ x (i : Slots (n x) limit), d * degree (cuts i).card < g x
  extended : ∀ x, d*b < g x
  permit : GuardTest E guard

theorem Runtime.comp (h : Runtime E d b limit degree q guard g m) (e : From E σ D) :
    Runtime D d b limit degree (fun z ↦ q (σ z)) (fun z ↦ guard (σ z))
      (fun z ↦ g (σ z)) (fun z ↦ m (σ z)) :=
  ⟨h.measure.comp e,h.copies.comp e,fun _ ↦ h.standard _,fun _ ↦ h.extended _,
    fun f ↦ h.permit (e.trans f)⟩

variable
    {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {res : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i}
    (l : ∀ i, Series (res i) (T i)) [∀ i, Algebra (S.k i) (L i)]
    (hl : ∀ i, algebraMap (S.k i) (L i) = (l i).base)
include hl in
theorem Runtime.weak (h : Runtime E d b limit degree q guard g m)
    (hx : Center E x) (hr : BoundRefs E width R)
    (hx' : Center E x') (hr' : BoundRefs E width R') :
    B E (fun z ↦ betterEq (l (χ z)) d degree (q z) (x z) (R z) (x' z) (R' z)) := by
  apply all_slots h.measure.labels
  intro j Y σ D e f hf
  exact (h.measure.comp e).compare l hl degree
    ⟨cuts_cost (j := j) hf,fun _ ↦ cuts_le _⟩
    (fun _ ↦ h.standard _ _) ((hr.comp e).atSlot j hf) ((hr'.comp e).atSlot j hf)
    (hx.comp e) (hx'.comp e)

include hl in
theorem Runtime.keeps (h : Runtime E d b limit degree q guard g m)
    (hx : Center E x) (hr : BoundRefs E width R) (hy : Points E y) (hy' : Points E y') :
    B E (fun z ↦ includes (l (χ z)) d b (q z) (x z) (R z) (y z) (y' z)) := by
  apply all_slots h.measure.labels
  intro j Y σ D e f hf
  exact (h.measure.comp e).preserves l hl (h.copies.comp e)
    ⟨cuts_cost (j := j) hf,fun _ ↦ cuts_le _⟩
    (fun _ ↦ h.extended _) ((hr.comp e).atSlot j hf)
    (hx.comp e) (hy.comp e) (hy'.comp e)

include hl in
theorem Runtime.advances (h : Runtime E d b limit degree q guard g m)
    (hs : View E width s) (hx : Center E x) (hr : BoundRefs E width R) :
    B E (fun z ↦ ValueSearch.advances (l (χ z)) d degree (q z) (guard z) (s z) (x z) (R z)) :=
  (h.permit (.refl E) x hx).and ((h.weak l hl hs.anchor hs.refs hx hr).and
    (h.weak l hl hx hr hs.anchor hs.refs).not)

include hl in
theorem Runtime.gains (h : Runtime E d b limit degree q guard g m)
    (hs : View E width s) {i : (x : X) → Fin (m x)} (hi : N E (fun x ↦ (i x).val))
    (hx : Center E x) :
    B E (fun z ↦ ValueSearch.gains (l (χ z)) d b degree (q z) (guard z) (s z) (i z) (x z)) := by
  have he := hs.edit (i := i) (b := x) hi hx
  exact (h.permit (.refl E) x hx).and
    ((h.weak l hl (hs.points (.refl E) i hi) hs.refs hx hs.refs).and
      ((h.keeps l hl hs.anchor hs.refs hs.points he.points).and
        (h.keeps l hl hs.anchor hs.refs he.points hs.points).not))

omit [Work S] in
theorem validSize_cost (hn : N E n) {j : Fin (limit+1)}
    {f : (x : X) → Fin j.val → Fin (n x)} (hf : Digits E f)
    {t : ℕ} {A : (x : X) → Finset (Fin (n x))}
    (hA : ∀ x, (A x).card = t) :
    B E (fun x ↦ validSize d (⟨j,f x⟩ : Slots (n x) limit) (A x)) := by
  apply SparseSet.reduce (R := fun x ↦ cuts (n := n x) (w := limit) ⟨j,f x⟩)
    ⟨cuts_cost (j := j) hf,fun _ ↦ cuts_le _⟩ hn
  intro Y σ D e v _ a _
  exact (B.const (t ≤ (d+1)^v+v)).congr (fun y ↦ by rw [validSize,hA,numbered_card (a y)])

end Runtime
end UValueSearch

end

/-!
# Two deterministic scans over literal physical states

First try strict improvements from any stored point. Then try to improve
the masked comparison set on a single point. A failure of both scans
leaves the state unchanged.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {res : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i}
    (l : ∀ i, Series (res i) (T i)) [∀ i, Algebra (S.k i) (L i)]
    {E : Env S χ} {n prec g m : X → ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {guard : (x : X) → Guard (n x) (S.k (χ x))} {d b width limit : ℕ} {degree : ℕ → ℕ}
    {x : (z : X) → Fin (n z) → S.k (χ z)}
    {s : (z : X) → Board (n z) limit (m z) (S.k (χ z))}
    (hl : ∀ i, algebraMap (S.k i) (L i) = (l i).base)

include hl in
theorem Runtime.fromPoint (h : Runtime E d b limit degree q guard g m)
    (hs : View E width s) (hx : Center E x) :
    Sweep E (fun z ↦ ValueSearch.fromPoint (S.H (χ z)) (l (χ z)) d width degree
      (q z) (guard z) (g z) (s z) (x z)) := by
  apply Sweep.slots h.measure.labels
  intro j Y σ D e i hi
  apply Sweep.bounded (h.measure.labels.comp e)
  intro t ht Z τ U f A a ha
  let R : (z : Z) → Refs (n (σ (τ z))) limit := fun z ↦
    Function.update (s (σ (τ z))).anchor.refs ⟨j,i (τ z)⟩ (A z)
  have hr : BoundRefs U width R :=
    (hs.comp (e.trans f)).refs.update j (hi.comp f)
      ⟨ha.members,fun z ↦ (numbered_card (a z)).le.trans ht⟩
  have hA := validSize_cost (d := d) (j := j) (h.measure.labels.comp (e.trans f))
    (hi.comp f) (A := A) (t := t) (fun z ↦ numbered_card (a z))
  apply Sweep.bounded (h.measure.labels.comp (e.trans f))
  intro w _ W ρ V k' W₀ r hW
  apply Sweep.assignment (h.measure.grid.comp ((e.trans f).trans k')) r
  intro J ψ D' p c hc
  let γ := (e.trans f).trans (k'.trans p)
  let y (z : J) := put (r (ψ z)) (x (σ (τ (ρ (ψ z)))))
    (fun v ↦ node (S.H (χ (σ (τ (ρ (ψ z)))))) (g (σ (τ (ρ (ψ z))))) (c z v))
  have hy : Center D' y :=
    cost_put (b := fun z ↦ x (σ (τ (ρ (ψ z))))) (hW.comp p) (hx.comp γ) (fun v ↦ F.grid (hc v))
  have hR := hr.comp (k'.trans p)
  have hq := h.comp γ
  exact Sweep.point ((hA.comp (k'.trans p)).and
    (hq.advances l hl (hs.comp γ) (x := y) hy hR))
    ((fresh_view (b := y) _ hy hR).pack hq.measure.labels hq.copies)

include hl in
theorem Runtime.restart (h : Runtime E d b limit degree q guard g m)
    (hs : View E width s) :
    Sweep E (fun z ↦ restartTrial (S.H (χ z)) (l (χ z)) d width degree (q z) (guard z) (g z) (s z)) := by
  apply Sweep.optional h.copies
  · exact h.fromPoint l hl hs (x := fun z ↦ (s z).anchor.center) hs.anchor
  · intro Y σ D e i hi
    exact (h.comp e).fromPoint l hl (hs.comp e)
      (x := fun z ↦ (s (σ z)).points (i z)) (hs.points e i hi)

include hl in
theorem Runtime.shift (h : Runtime E d b limit degree q guard g m)
    (hs : View E width s) :
    Sweep E (fun z ↦ shiftTrial (S.H (χ z)) (l (χ z)) d b width degree (q z) (guard z) (g z) (s z)) := by
  apply Sweep.index h.copies
  intro Y σ D e i hi
  apply Sweep.bounded (h.measure.labels.comp e)
  intro t _ Z τ U f A a ha
  apply Sweep.assignment (h.measure.grid.comp (e.trans f)) a
  intro W ρ V k' c hc
  let γ := e.trans (f.trans k')
  let j := fun z ↦ i (τ (ρ z))
  let y (z : W) := put (a (ρ z)) ((s (σ (τ (ρ z)))).points (j z))
    (fun v ↦ node (S.H (χ (σ (τ (ρ z))))) (g (σ (τ (ρ z)))) (c z v))
  have hj := hi.comp (f.trans k')
  have hy : Center V y :=
    cost_put (b := fun z ↦ (s (σ (τ (ρ z)))).points (j z)) (ha.comp k') (hs.points γ j hj) (fun v ↦ F.grid (hc v))
  have hq := h.comp γ
  exact Sweep.point (hq.gains l hl (hs.comp γ) (i := j) (x := y) hj hy)
    (((hs.comp γ).edit (i := j) (b := y) hj hy).pack hq.measure.labels hq.copies)

include hl in
theorem Runtime.round (h : Runtime E d b limit degree q guard g m)
    (hs : View E width s) :
    HasRun E (fun z ↦ roundTrial (S.H (χ z)) (l (χ z)) d b width degree (q z) (guard z) (g z) (s z)) := by
  have h₀ := h.restart l hl hs
  have h₁ := h.shift l hl hs
  apply HasRun.split h₀.test
  · intro Y σ D e hx
    exact (h₀.take e hx).mono (fun _ _ ↦ Or.inl)
  · intro Y σ D e hx
    apply HasRun.split (h₁.test.comp e)
    · intro Z τ U f hy
      exact (h₁.take (e.trans f) hy).mono (fun z _ h ↦ Or.inr ⟨hx (τ z),Or.inl h⟩)
    · intro Z τ U f hy
      exact ⟨_,(hs.pack h.measure.labels h.copies).comp (e.trans f),fun z ↦
        Or.inr ⟨hx (τ z),Or.inr ⟨hy z,rfl⟩⟩⟩

end UValueSearch

end

/-!
# Iterating the deterministic controller for an explicit number of rounds

The loop relation binds the mathematical state to its packed runtime
representation. Reachable centers satisfy a linear height recurrence.
Bits of a polynomially growing value bound are sufficient for the loop
rule, including values of the temporary packed membership arrays.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I} [Work S]
    {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {res : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i}
    (l : ∀ i, Series (res i) (T i)) [∀ i, Algebra (S.k i) (L i)]
    {E : Env S χ} {n prec g m : X → ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {guard : (x : X) → Guard (n x) (S.k (χ x))} {d b width limit : ℕ} {degree : ℕ → ℕ}
    (hl : ∀ i, algebraMap (S.k i) (L i) = (l i).base)

omit [Work S] in
theorem liveTop_bits {top i : X → ℕ} (ht : Bits E top) (hg : N E g) (hi : N E i) :
    Bits E (fun x ↦ liveTop (top x) (g x) (i x)) :=
  ht.add (hi.small.bits.mul (hg.small.bits.add (.const 3)))

include hl in
theorem Runtime.iterate (h : Runtime E d b limit degree q guard g m)
    (hx : Center E (fun x ↦ (guard x).start))
    {steps : X → ℕ} (hs : N E steps)
    {top : X → ℕ} (ht : Bits E top)
    (hmax : ∀ x i, hgt (S.H (χ x)) ((guard x).start i) ≤ top x)
    (inv : (x : X) → ℕ → Board (n x) limit (m x) (S.k (χ x)) → Prop)
    (init : ∀ x, inv x 0 (fresh (m x) (guard x).start (fun _ ↦ ∅)))
    (refs : ∀ x i, i ≤ steps x → ∀ s, inv x i s → ∀ j, (s.anchor.refs j).card ≤ width)
    (next : ∀ x i, i < steps x → ∀ s, inv x i s →
      ∀ out, roundTrial (S.H (χ x)) (l (χ x)) d b width degree (q x) (guard x) (g x) s out →
      ∀ top, Fits (S.H (χ x)) s top → ∃ y,
        out = packBoard (S.H (χ x)) y ∧ inv x (i+1) y ∧ Fits (S.H (χ x)) y (top + (g x+3))) :
    ∃ s : (x : X) → Board (n x) limit (m x) (S.k (χ x)), View E width s ∧
      ∀ x, inv x (steps x) (s x) ∧ Fits (S.H (χ x)) (s x) (liveTop (top x) (g x) (steps x)) := by
  let r (x : X) (i : ℕ) (out : Val (S.K (χ x))) :=
    ∃ s, out = packBoard (S.H (χ x)) s ∧ inv x i s ∧ Fits (S.H (χ x)) s (liveTop (top x) (g x) i)
  have h0 : HasRun E (fun x ↦ r x 0) := by
    have hv := fresh_view m (b := fun x ↦ (guard x).start) hx
      (no_refs (E := E) (L := limit) (w := width) (n := n))
    refine ⟨_,hv.pack h.measure.labels h.copies,fun x ↦ ⟨_,rfl,init x,?_⟩⟩
    change Fits (S.H (χ x)) _ (top x + 0*(g x+3))
    rw [zero_mul,add_zero]
    exact ⟨hmax x,fun _ ↦ hmax x⟩
  have fit : Loop.Fits E steps r := by
    refine ⟨_,board_bits limit h.measure.labels h.copies
      (liveTop_bits ht h.measure.grid hs),?_⟩
    rintro x i hi _ ⟨s,rfl,_,hb⟩
    apply board_height
    have he : liveTop (top x) (g x) i ≤ liveTop (top x) (g x) (steps x) :=
      Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
    exact ⟨fun j ↦ (hb.1 j).trans he,fun j z ↦ (hb.2 j z).trans he⟩

  have run : HasRun E (fun x ↦ r x (steps x)) := by
    apply P.iterate hs r h0 fit
    intro Y σ D e i hi hlt v hv hr
    choose s hpack hf hb using hr
    have hD := h.comp e
    have view : View D width s :=
      unpack_board hD.measure.labels (hv.congr hpack)
        (liveTop_bits (ht.comp e) hD.measure.grid hi) hb
          (fun y ↦ refs _ _ (hlt y).le _ (hf y))
    apply (hD.round l hl view).mono
    intro y out hout
    obtain ⟨z,hz,hz',hfit⟩ := next _ _ (hlt y) _ (hf y) out hout _ (hb y)
    refine ⟨z,hz,hz',?_⟩
    rw [liveTop_step]
    exact hfit
  obtain ⟨v,hv,hr⟩ := run
  choose s hpack hf hb using hr
  exact ⟨s,unpack_board h.measure.labels (hv.congr hpack)
    (liveTop_bits ht h.measure.grid hs) hb (fun x ↦ refs _ _ le_rfl _ (hf x)),
    fun x ↦ ⟨hf x,hb x⟩⟩

end UValueSearch

end

/-!
# End-to-end deterministic pooled selection

Every field value in this theorem is obtained by a program over the
physical field. The proof-only input Ready is discharged separately by
the determinant-specific certificate, with the same explicit clock.
-/

noncomputable section
set_option autoImplicit false

namespace UValueSearch

open ValueSearch UCost UCost.RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface WSlope.Global
open scoped Classical

variable {S : Spec} {X : Type} {χ : X → S.I}
    {L Γ : S.I → Type} [∀ i, Field (L i)] [∀ i, LinearOrderedCommGroupWithZero (Γ i)]
    {u : ∀ i, Valuation (L i) (Γ i)} {res : ∀ i, Data (u i) (S.k i)} {T : ∀ i, L i}
    (l : ∀ i, Series (res i) (T i)) [∀ i, Algebra (S.k i) (L i)]
    {E : Env S χ}
    {n prec g top m steps : X → ℕ} {d b limit width units height : ℕ} {degree : ℕ → ℕ}
    {q : (x : X) → Family (n x) (prec x) (S.k (χ x))}
    {guard : (x : X) → Guard (n x) (S.k (χ x))}

theorem copies_cost (limit d b units : ℕ) (hn : N E n) (hp : N E prec) :
    N E (fun x ↦ copies (n x) (prec x) limit d b units) :=
  (((((hn.add (.const 1)).pow limit).mul hp).mul (.const units)).mul
    (.const (rowsLimit d limit b))).add (.const 1)

theorem attempts_cost (limit d b : ℕ) (hn : N E n) (hm : N E m) :
    N E (fun x ↦ attempts (n x) limit d b (m x)) :=
  ((N.const (limit+1)).mul ((hn.add (.const 1)).pow limit)).mul
    (((N.const 2).mul (hm.add (.const 1))).pow (rowsLimit d limit b))

theorem bill_cost (limit d b units : ℕ) (hn : N E n) (hp : N E prec) :
    N E (fun x ↦ tailBill (n x) (prec x) limit d b units) :=
  ((attempts_cost limit d b hn (copies_cost limit d b units hn hp)).add (.const 1)).mul
    (.const (d*b))

theorem steps_cost (limit d b units height : ℕ) (hn : N E n) (hp : N E prec) :
    N E (fun x ↦ maxSteps (n x) (prec x) limit d b units height) :=
  ((((N.const (limit+1)).mul ((hn.add (.const 1)).pow limit)).mul
    ((hp.mul (.const height)).add (.const 1))).add (.const 1)).mul
      ((attempts_cost limit d b hn (copies_cost limit d b units hn hp)).add (.const 1))

def ReadFree (E : Env S χ)
    (R : (x : X) → (j : ℕ) → Block j (Fin (n x)) → Finset (Fin (n x))) : Prop :=
  ∀ {Y : Type} {σ : Y → X} {D : Env S (χ ∘ σ)}, From E σ D →
    ∀ (j : ℕ) (e : (y : Y) → Block j (Fin (n (σ y)))),
      (∀ z, N D (fun y ↦ (e y z).val)) →
      ∀ i : (y : Y) → Fin (n (σ y)), N D (fun y ↦ (i y).val) →
        B D (fun y ↦ i y ∈ R (σ y) j (e y))

theorem ReadRefs.export {R : (x : X) → Refs (n x) limit} (h : ReadRefs E R) :
    ReadFree E (fun x ↦ refOf (R x)) := by
  intro Y σ D e j i hi z hz
  by_cases hj : j ≤ limit
  · simp only [refOf,dif_pos hj]
    exact h ⟨j,Nat.lt_succ_of_le hj⟩ e (fun y ↦ i y) hi (.refl D) z hz
  · exact (B.const False).congr (fun _ ↦ by simp [refOf,hj])

variable [Work S]

theorem scan (hl : ∀ i, algebraMap (S.k i) (L i) = (l i).base)
    (hd : 1 ≤ d) (hn : N E n) (hp : N E prec) (hg : N E g)
    (hm : N E m) (hs : N E steps)
    (he : OldEval E q) (hc : GuardTest E guard)
    (hstart : Center E (fun x ↦ (guard x).start))
    (ht : Bits E top) (hh : ∀ x i, hgt (S.H (χ x)) ((guard x).start i) ≤ top x)
    (out : (x : X) → (Fin (n x) → S.k (χ x)) → Refs (n x) limit → Prop)
    (hz : ∀ x, Ready (S.H (χ x)) (l (χ x)) d b limit width degree (q x) (guard x) (g x)
      (m x) (steps x) (out x)) :
    ∃ θ : (x : X) → Fin (n x) → S.k (χ x), ∃ R : (x : X) → Refs (n x) limit,
      Center E θ ∧ ReadRefs E R ∧ (∀ x, out x (θ x) (R x)) ∧
      ∀ x i, hgt (S.H (χ x)) (θ x i) ≤ liveTop (top x) (g x) (steps x) := by
  have h : Runtime E d b limit degree q guard g m :=
    ⟨⟨⟨hp,he,fun x ↦ (hz x).deg⟩,hg,hn,hd⟩,hm,fun x ↦ (hz x).standard,
      fun x ↦ (hz x).extended,hc⟩
  choose inv init small next last using (fun x ↦ (hz x).proof)
  obtain ⟨s,hv,hw⟩ := h.iterate l hl (width := width) hstart hs ht hh inv init small next
  exact ⟨fun x ↦ (s x).anchor.center,fun x ↦ (s x).anchor.refs,hv.anchor,hv.refs.read,
    fun x ↦ last x _ (hw x).1,fun x ↦ (hw x).2.1⟩

theorem chooseSetting (hl : ∀ i, algebraMap (S.k i) (L i) = (l i).base)
    (hd : 1 ≤ d) (hn : N E n) (hp : N E prec) (hg : N E g)
    (he : OldEval E q) (hc : GuardTest E guard)
    (hstart : Center E (fun x ↦ (guard x).start))
    (ht : Bits E top) (hh : ∀ x i, hgt (S.H (χ x)) ((guard x).start i) ≤ top x)
    (out : (x : X) → Setting (n x) (S.k (χ x)) → Prop)
    {a : ℕ}
    (hz : ∀ x, Ready (S.H (χ x)) (l (χ x)) d b limit width degree (q x) (guard x) (g x)
      (copies (n x) (prec x) limit d b units)
      (maxSteps (n x) (prec x) limit d b units height)
      (fun θ R ↦ out x (exportSetting a θ R))) :
    ∃ θ : (x : X) → Fin (n x) → S.k (χ x),
    ∃ R : (x : X) → (j : ℕ) → Block j (Fin (n x)) → Finset (Fin (n x)),
      Center E θ ∧ ReadFree E R ∧ (∀ x, out x (specific a (θ x) (R x))) ∧
      ∀ x i, hgt (S.H (χ x)) (θ x i) ≤ liveTop (top x) (g x)
        (maxSteps (n x) (prec x) limit d b units height) := by
  obtain ⟨θ,R,hθ,hR,ho,hb⟩ := scan l hl hd hn hp hg
    (copies_cost limit d b units hn hp) (steps_cost limit d b units height hn hp)
    (q := q) (guard := guard) he hc hstart ht hh
    (fun x θ R ↦ out x (exportSetting a θ R)) hz
  exact ⟨θ,fun x ↦ refOf (R x),hθ,hR.export,ho,hb⟩

end UValueSearch

end
