import WeightedEdmonds.Algorithm.State
import WeightedEdmonds.Model.Matrix
import WeightedEdmonds.Search.Certificates

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost RCost MvPolynomial
open WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {g : X → ℕ}

def node (H : K → ℕ) [Work H k] (g : ℕ) (i : Fin g) : k := Cost.grid H i.val

theorem node_inj (H : K → ℕ) [Work H k] (m : ℕ) :
    Function.Injective (node H m : Fin m → k) :=
  (grid_inj H k).comp Fin.val_injective

def gridSet (H : K → ℕ) [Work H k] (m : ℕ) : Finset k :=
  Finset.univ.image (node H m)

theorem grid_card (H : K → ℕ) [Work H k] (m : ℕ) :
    (gridSet H m : Finset k).card = m := by
  rw [gridSet,Finset.card_image_of_injective _ (node_inj H m),Finset.card_univ,Fintype.card_fin]

end ValueSearch

end

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost RCost MvPolynomial
open WScaling.Change.Search WScaling.Interface WeightedCube.Carrier WeightedCube.Table
open scoped Classical

variable {K k X : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n : X → ℕ} {d t : ℕ}
    {A : (x : X) → Finset (Fin (n x))} {a : (x : X) → Fin t ≃ A x} {v : (x : X) → Fin (n x) → k}

def nodes (H : K → ℕ) [Work H k] (d : ℕ) : Nodes d k :=
  ⟨node H _,node_inj H _⟩

def ofTuple {n : ℕ} {A : Finset (Fin n)} (a : Fin t ≃ A)
    (α : Fin t → Fin (d+1)) : Rows A d := α ∘ a.symm

def labelsOf {n : ℕ} {A : Finset (Fin n)} (a : Fin t ≃ A) (L : List (Fin t)) :=
  L.map (fun j ↦ (a j).val)

theorem ofTuple_apply {n : ℕ} {A : Finset (Fin n)} (a : Fin t ≃ A)
    (α : Fin t → Fin (d+1)) (j : Fin t) :
    digits A (ofTuple a α) (a j).val = α j := by
  simp [digits,ofTuple,(a j).property]

theorem labelsOf_mem {n : ℕ} {A : Finset (Fin n)} (a : Fin t ≃ A) (j : Fin n) :
    j ∈ labelsOf a (List.finRange t) ↔ j ∈ A := by
  rw [labelsOf,List.mem_map]
  constructor
  · rintro ⟨v,_,rfl⟩
    exact (a v).property
  · intro h
    obtain ⟨v,hv⟩ := a.surjective ⟨_,h⟩
    exact ⟨v,by simp,congrArg Subtype.val hv⟩

end ValueSearch

end

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost WScaling.Change.Search
open scoped Classical

variable {X : Type} {n : X → ℕ} {t : ℕ} {A : (x : X) → Finset (Fin (n x))} {a : (x : X) → Fin t ≃ A x}

theorem numbered_card {n : ℕ} {A : Finset (Fin n)} (a : Fin t ≃ A) :
    A.card = t := by simpa using (Fintype.card_congr a).symm

def enumerated {n : ℕ} {A : Finset (Fin n)} (f : Fin t ↪ Fin n)
    (h : labels f = A) : Fin t ≃ A :=
  Equiv.ofBijective (fun j ↦ (⟨f j,h ▸ (in_labels f _).mpr ⟨j,rfl⟩⟩ : A)) (by
    constructor
    · exact fun _ _ e ↦ f.injective (congrArg Subtype.val e)
    · intro i
      obtain ⟨j,hj⟩ := (in_labels f i.val).mp (h.symm ▸ i.property)
      exact ⟨j,Subtype.ext hj⟩)

def listing {n : ℕ} {A : Finset (Fin n)} (a : Fin t ≃ A) : Fin t ↪ Fin n :=
  ⟨fun j ↦ (a j).val,fun _ _ h ↦ a.injective (Subtype.ext h)⟩

theorem listed {n : ℕ} {A : Finset (Fin n)} (a : Fin t ≃ A) :
    labels (listing a) = A := by
  ext i
  rw [in_labels]
  constructor
  · rintro ⟨j,rfl⟩
    exact (a j).property
  · intro h
    obtain ⟨j,hj⟩ := a.surjective ⟨_,h⟩
    exact ⟨j,congrArg Subtype.val hj⟩

end ValueSearch

end

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost WScaling.Change.Search
open scoped Classical

variable {K X : Type} [Field K] {n : X → ℕ} {L : ℕ}

abbrev Refs (n L : ℕ) := Slots n L → Finset (Fin n)

def packRefs (K : Type) {n : ℕ} (R : Refs n L) : Val K :=
  .vec (L+1) (fun j ↦
    .vec (n^j.val) (fun c ↦ .vec n (fun i ↦ .flag (i ∈ R ⟨j,(radix n j.val).symm c⟩))))

end ValueSearch

end

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost RCost WScaling.Change.Search
open scoped Classical

abbrev Board (n L m : ℕ) (k : Type) := Sheet (Fin n) k (Slots n L) m

def fresh {k : Type} {n L : ℕ} (m : ℕ) (b : Fin n → k) (R : Refs n L) : Board n L m k :=
  Sheet.start m ⟨b,R⟩

def edit {k : Type} {n L m : ℕ} (x : Board n L m k) (i : Fin m) (b : Fin n → k) :
    Board n L m k := ⟨x.anchor,Function.update x.points i b⟩

variable {K X k : Type} [Field K] [Field k] {H : K → ℕ} [Work H k] {n m : X → ℕ} {L : ℕ}
    {s : (x : X) → Board (n x) L (m x) k} {b : (x : X) → Fin (n x) → k} {R : (x : X) → Refs (n x) L}

def packCenter (H : K → ℕ) [Work H k] {n : ℕ} (b : Fin n → k) : Val K :=
  .vec n (enc H ∘ b)

def packBoard (H : K → ℕ) [Work H k] {n m : ℕ} (s : Board n L m k) : Val K :=
  .pair (packCenter H s.anchor.center)
    (.pair (.vec m (packCenter H ∘ s.points)) (packRefs K s.anchor.refs))

def Fits (H : K → ℕ) [Work H k] {n m : ℕ} (s : Board n L m k) (top : ℕ) : Prop :=
  (∀ i, hgt H (s.anchor.center i) ≤ top) ∧
    (∀ j i, hgt H (s.points j i) ≤ top)

variable {top : X → ℕ}

def refTop (n L : ℕ) :=
  max (nb (L+1)) (max (nb ((n+1)^L)) (max (nb n) (nb 1)))

omit [Field K] in
theorem refs_height (H : K → ℕ) {n : ℕ} (R : Refs n L) :
    (packRefs K R).height H ≤ refTop n L := by
  simp only [packRefs,refTop,Val.height]
  apply max_le_max le_rfl
  apply Finset.sup_le
  intro j _
  apply max_le_max
  · exact nb_mono ((Nat.pow_le_pow_left (Nat.le_succ n) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_of_lt_succ j.isLt)))
  apply Finset.sup_le
  intro c _
  apply max_le_max le_rfl
  apply Finset.sup_le
  intro i _
  simp only [Val.flag,Val.height]
  exact nb_mono (by split <;> omega)

def boardTop (n L m top : ℕ) :=
  max (max (nb n) top) (max (max (nb m) (max (nb n) top)) (refTop n L))

theorem board_height (H : K → ℕ) [Work H k] {n m top : ℕ} {s : Board n L m k}
    (h : Fits H s top) : (packBoard H s).height H ≤ boardTop n L m top := by
  have h₀ (b : Fin n → k) (hb : ∀ i, hgt H (b i) ≤ top) :
      (packCenter H b).height H ≤ max (nb n) top := by
    rw [packCenter,Val.height]
    exact max_le_max le_rfl (Finset.sup_le fun i _ ↦ (height_enc H _).trans (hb i))
  rw [packBoard,Val.height,Val.height,Val.height]
  exact max_le_max (h₀ _ h.1)
    (max_le_max (max_le_max le_rfl (Finset.sup_le fun j _ ↦ h₀ _ (h.2 j))) (refs_height H _))

end ValueSearch

end

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {k L Γ : Type} [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation L Γ} {res : Data u k} {T : L} (l : Series res T)
    [Algebra k L] {n prec m : ℕ} (d b : ℕ) (degree : ℕ → ℕ)
    (q : Family n prec k) {limit : ℕ}

def betterEq (x : Fin n → k) (R : Refs n limit) (y : Fin n → k) (R' : Refs n limit) :=
  ∀ i : Slots n limit,
    (basis L d degree i).score (R i) (l.base ∘ x) (truncated T q) (T^prec) u ≤
    (basis L d degree i).score (R' i) (l.base ∘ y) (truncated T q) (T^prec) u

def includes (x : Fin n → k) (R : Refs n limit)
    (y y' : Pool (Fin n) k m) :=
  ∀ i : Slots n limit, ∀ v : Mask (standardObserver L d (cuts i) b) m,
    Met (standardObserver L d (cuts i) b) (R i) (l.base ∘ x) (truncated T q) (T^prec) u
      (liftPool l y) v.1 v.2 →
    Met (standardObserver L d (cuts i) b) (R i) (l.base ∘ x) (truncated T q) (T^prec) u
      (liftPool l y') v.1 v.2

def approved (g : Guard n k) (x : Fin n → k) :=
  ∀ i, eval x (g.f i) ≠ 0

def validSize (d : ℕ) (i : Slots n limit) (A : Finset (Fin n)) :=
  A.card ≤ (d+1)^(cuts i).card + (cuts i).card

def advances (g : Guard n k) (s : Board n limit m k)
    (x : Fin n → k) (R : Refs n limit) :=
  approved g x ∧ betterEq l d degree q s.anchor.center s.anchor.refs x R ∧
    ¬ betterEq l d degree q x R s.anchor.center s.anchor.refs

def gains (g : Guard n k) (s : Board n limit m k) (i : Fin m) (x : Fin n → k) :=
  approved g x ∧ betterEq l d degree q (s.points i) s.anchor.refs x s.anchor.refs ∧
    includes l d b q s.anchor.center s.anchor.refs s.points (edit s i x).points ∧
    ¬ includes l d b q s.anchor.center s.anchor.refs (edit s i x).points s.points

section Runtime

end Runtime
end ValueSearch

end

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {K k L Γ : Type} [Field K] [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    (H : K → ℕ) [Work H k] {u : Valuation L Γ} {res : Data u k} {T : L}
    (l : Series res T) [Algebra k L]

section Physical

variable {n prec m limit : ℕ} (d b width : ℕ) (degree : ℕ → ℕ)
    (q : Family n prec k) (guard : Guard n k) (g : ℕ) (s : Board n limit m k)

def displace (b : Fin n → k) (R : Finset (Fin n)) (v : R → k) := b + extend R v

def fromPoint (x : Fin n → k) (out : Val K) : Prop :=
  ∃ i : Slots n limit, ∃ A : Finset (Fin n), A.card ≤ width ∧
    ∃ R : Finset (Fin n), R.card ≤ width + width ∧
    ∃ v : R → k, (∀ j, v j ∈ gridSet H g) ∧
      (validSize d i A ∧
        advances l d degree q guard s (displace x R v) (Function.update s.anchor.refs i A)) ∧
      out = packBoard H (fresh m (displace x R v) (Function.update s.anchor.refs i A))

def restartTrial (out : Val K) : Prop :=
  ∃ j : Option (Fin m), fromPoint H l d width degree q guard g s (s.source j).center out

def shiftTrial (out : Val K) : Prop :=
  ∃ i : Fin m, ∃ R : Finset (Fin n), R.card ≤ width ∧
    ∃ v : R → k, (∀ j, v j ∈ gridSet H g) ∧
      gains l d b degree q guard s i (displace (s.points i) R v) ∧
      out = packBoard H (edit s i (displace (s.points i) R v))

def roundTrial (out : Val K) : Prop :=
  restartTrial H l d width degree q guard g s out ∨
  ((¬ ∃ v, restartTrial H l d width degree q guard g s v) ∧
    (shiftTrial H l d b width degree q guard g s out ∨
      ((¬ ∃ v, shiftTrial H l d b width degree q guard g s v) ∧ out = packBoard H s)))

end Physical

end ValueSearch

end

/-!
# Agreement of runtime predicates with the abstract scan rules

The ring embedding is applied only to state-test specifications in
these proofs. It is not a step of the numerical algorithm.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {k L Γ : Type} [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    {u : Valuation L Γ} {res : Data u k} {T : L}
    (l : Series res T) {n d m prec limit : ℕ}

def liftBoard (s : Board n limit m k) : Board n limit m L :=
  ⟨⟨l.base ∘ s.anchor.center,s.anchor.refs⟩,liftPool l s.points⟩

theorem lift_displace (x : Fin n → k) (R : Finset (Fin n)) (v : R → k) :
    WeightedCube.Carrier.after u R (l.base ∘ x) (l.constants ∘ v) =
      l.base ∘ displace x R v := by
  funext i
  by_cases hi : i ∈ R <;> simp [displace,WeightedCube.Carrier.after,moved,extend,hi]
  rfl

theorem lift_source (s : Board n limit m k) (j : Option (Fin m)) :
    ((liftBoard l s).source j).center = l.base ∘ (s.source j).center := by
  cases j <;> rfl

variable [Algebra k L] (R : Layout n d L k) (q : Family n prec k) (hq : PerDegree d q)
    (s : Board n R.limit m k)

omit [Algebra k L] in
theorem validSize_iff (i : Slots n R.limit) (A : Finset (Fin n)) :
    A.card ≤ (basis L d R.B i).count ↔ validSize d i A := by
  have hc : (basis L d R.B i).count = (d+1)^(cuts i).card + (cuts i).card := by
    change Fintype.card (WeightedCube.Carrier.Rows (cuts i) d ⊕ ↥(cuts i)) = _
    exact Plan.Assignment.entry_card d (cuts i)
  rw [hc]
  rfl

theorem better_iff (x : Fin n → k) (A : Refs n R.limit) :
    Sheet.better (R.plan l q hq) (liftBoard l s) ⟨l.base ∘ x,A⟩ ↔
      advances l d R.B q R.guards s x A := by
  refine and_congr (R.guards.satisfied_iff l x) (and_congr Iff.rfl ?_)
  constructor
  · rintro ⟨i,h⟩ h'
    exact not_le.mpr h (h' i)
  · intro h
    by_contra he
    exact h (fun i ↦ le_of_not_gt (fun hi ↦ he ⟨i,hi⟩))

theorem abstract_reset (j : Option (Fin m)) (i : Slots n R.limit)
    (W A : Finset (Fin n)) (v : W → k) :
    Sheet.reset (R.plan l q hq) (liftBoard l s) j i W A ((R.plan l q hq).lift ∘ v) =
      ⟨l.base ∘ displace (s.source j).center W v,Function.update s.anchor.refs i A⟩ := by
  rw [Sheet.reset]
  apply congrArg₂ State.mk
  · rw [lift_source]
    exact lift_displace l _ W v
  · funext a
    by_cases h : a = i
    · subst a
      simp only [Function.update_self]
    · simp only [Function.update,h]
      rfl

theorem reset_iff (j : Option (Fin m)) (i : Slots n R.limit)
    (W A : Finset (Fin n)) (v : W → k) :
    Sheet.accept (R.plan l q hq) (liftBoard l s) j i W A v ↔
      W.card ≤ R.width + R.width ∧ validSize d i A ∧
      (∀ z, v z ∈ R.grid) ∧
      advances l d R.B q R.guards s (displace (s.source j).center W v)
        (Function.update s.anchor.refs i A) := by
  unfold Sheet.accept
  refine and_congr Iff.rfl (and_congr (validSize_iff R i A) (and_congr Iff.rfl ?_))
  rw [abstract_reset,better_iff]

theorem reset_data (j : Option (Fin m)) (i : Slots n R.limit)
    (W A : Finset (Fin n)) (v : W → k) :
    Sheet.start m (Sheet.reset (R.plan l q hq) (liftBoard l s) j i W A
      ((R.plan l q hq).lift ∘ v)) =
      liftBoard l (fresh m (displace (s.source j).center W v)
        (Function.update s.anchor.refs i A)) := by
  rw [abstract_reset]
  rfl

theorem replace_data (i : Fin m) (W : Finset (Fin n)) (v : W → k) :
    Sheet.replace (R.plan l q hq) (liftBoard l s) i W ((R.plan l q hq).lift ∘ v) =
      liftBoard l (edit s i (displace (s.points i) W v)) := by
  unfold Sheet.replace liftBoard edit
  apply congrArg (Sheet.mk _)
  funext j
  by_cases hj : j = i
  · subst j
    rw [revise_active]
    simpa only [liftPool,Function.update_self] using lift_displace l (s.points i) W v
  rw [revise_idle _ _ _ _ hj]
  simp only [liftPool,Function.update_of_ne hj]

variable (b : ℕ)

theorem progress_iff (i : Fin m) (x : Fin n → k) :
    Sheet.Progress (R.plan l q hq) b (liftBoard l s) (liftBoard l (edit s i x)) ↔
      includes l d b q s.anchor.center s.anchor.refs s.points (edit s i x).points ∧
      ¬ includes l d b q s.anchor.center s.anchor.refs (edit s i x).points s.points := by
  constructor
  · rintro ⟨hp,v,hv,hw⟩
    exact ⟨fun j a ↦ hp ⟨j,a⟩,fun h ↦ hv (h v.1 v.2 hw)⟩
  · rintro ⟨hp,hm⟩
    refine ⟨fun v ↦ hp v.1 v.2,?_⟩
    by_contra hx
    exact hm (fun j a h ↦ Classical.byContradiction fun h' ↦ hx ⟨⟨j,a⟩,h',h⟩)

theorem win_iff (i : Fin m) (W : Finset (Fin n)) (v : W → k) :
    Sheet.Win (R.plan l q hq) b (liftBoard l s) i W ((R.plan l q hq).lift ∘ v) ↔
      W.card ≤ R.width ∧
      gains l d b R.B q R.guards s i (displace (s.points i) W v) := by
  rw [Sheet.Win,replace_data,progress_iff,gains]
  have he := lift_displace l (s.points i) W v
  change WeightedCube.Carrier.after (R.plan l q hq).u W ((liftBoard l s).points i)
    ((R.plan l q hq).lift ∘ v) = _ at he
  rw [he]
  exact and_congr Iff.rfl (and_congr (R.guards.satisfied_iff l _) Iff.rfl)

end ValueSearch

end

/-!
# Every round advances the abstract proof invariant

Failure of a numerical search excludes even a hypothetical valued
state obtained by a legal trial. Each new point is formed by adding
one grid value per chosen coordinate, so its intrinsic scalar heights
increase by at most the grid size plus a fixed constant.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {K k L Γ : Type} [Field K] [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    {H : K → ℕ} [Work H k] {u : Valuation L Γ} {res : Data u k} {T : L}
    (l : Series res T) {n d m prec g top : ℕ}

theorem height_displace (x : Fin n → k) (hx : ∀ i, hgt H (x i) ≤ top)
    (R : Finset (Fin n)) (v : R → k) (hv : ∀ j, v j ∈ gridSet H g) (i : Fin n) :
    hgt H (displace x R v i) ≤ top + (g+3) := by
  by_cases hi : i ∈ R
  · obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (hv ⟨i,hi⟩)
    rw [displace,Pi.add_apply,extend,dif_pos hi,← hj]
    exact (hgt_add H _ _).trans (by
      have h : hgt H (node H g j : k) ≤ j.val + 2 := hgt_grid H k _
      have := hx i
      omega)
  · simp only [displace,Pi.add_apply,extend,dif_neg hi,add_zero]
    exact (hx i).trans (Nat.le_add_right ..)

variable [Algebra k L] (R : Layout n d L k) (q : Family n prec k) (hq : PerDegree d q)
    (s : Board n R.limit m k) (hg : R.grid = gridSet H g)

include hg in
theorem quiet_of_failure
    (h : ¬ ∃ out, restartTrial H l d R.width R.B q R.guards g s out) :
    Sheet.Quiet (R.plan l q hq) (liftBoard l s) := by
  rintro ⟨_,j,i,W,A,v,h₀,_⟩
  obtain ⟨hW,hA,hv,hb⟩ := (reset_iff l R q hq s j i W A v).mp h₀
  have hsize := (validSize_iff R i A).mpr hA
  rw [hg] at hv
  exact h ⟨_,j,i,A,hsize.trans (R.small i),W,hW,v,hv,⟨hA,hb⟩,rfl⟩

include hg in
theorem restart_of_hit {out : Val K}
    (h : restartTrial H l d R.width R.B q R.guards g s out) (hs : Fits H s top) :
    ∃ y, Sheet.Jump (R.plan l q hq) (liftBoard l s) (liftBoard l y) ∧
      out = packBoard H y ∧ Fits H y (top + (g+3)) := by
  obtain ⟨j,i,A,_,W,hW,v,hv,⟨hA,hb⟩,rfl⟩ := h
  have hx : ∀ i, hgt H ((s.source j).center i) ≤ top := by
    cases j with
    | none => exact hs.1
    | some i => exact hs.2 i
  have hx' := height_displace _ hx W v hv
  rw [← hg] at hv
  refine ⟨fresh m _ _,⟨j,i,W,A,v,(reset_iff l R q hq s j i W A v).mpr ⟨hW,hA,hv,hb⟩,
    (reset_data l R q hq s j i W A v).symm⟩,rfl,?_,?_⟩
  · exact hx'
  · exact fun _ ↦ hx'

variable (b : ℕ)

include hg in
theorem no_move_of_failure
    (h : ¬ ∃ out, shiftTrial H l d b R.width R.B q R.guards g s out) :
    ¬ ∃ y, Sheet.Move (R.plan l q hq) b (liftBoard l s) y := by
  rintro ⟨_,i,W,v,hv,hw,_⟩
  obtain ⟨hW,hb⟩ := (win_iff l R q hq s b i W v).mp hw
  change ∀ j, v j ∈ R.grid at hv
  rw [hg] at hv
  exact h ⟨_,i,W,hW,v,hv,hb,rfl⟩

include hg in
theorem move_of_hit {out : Val K}
    (h : shiftTrial H l d b R.width R.B q R.guards g s out) (hs : Fits H s top) :
    ∃ y, Sheet.Move (R.plan l q hq) b (liftBoard l s) (liftBoard l y) ∧
      out = packBoard H y ∧ Fits H y (top + (g+3)) := by
  obtain ⟨i,W,hW,v,hv,hb,rfl⟩ := h
  have hx := height_displace _ (hs.2 i) W v hv
  rw [← hg] at hv
  refine ⟨edit s i _,⟨i,W,v,hv,(win_iff l R q hq s b i W v).mpr ⟨hW,hb⟩,
    (replace_data l R q hq s i W v).symm⟩,rfl,?_,?_⟩
  · exact fun j ↦ (hs.1 j).trans (Nat.le_add_right ..)
  · intro j
    by_cases hj : j = i
    · subst j
      simp only [edit,Function.update_self]
      exact hx
    · simp only [edit,Function.update_of_ne hj]
      exact fun z ↦ (hs.2 j z).trans (Nat.le_add_right ..)

include hg in
theorem round_step {out : Val K}
    (h : roundTrial H l d b R.width R.B q R.guards g s out) (hs : Fits H s top) :
    ∃ y, Sheet.Step (R.plan l q hq) b (liftBoard l s) (liftBoard l y) ∧
      out = packBoard H y ∧ Fits H y (top + (g+3)) := by
  rcases h with hr|⟨h₀,hm|⟨h₁,rfl⟩⟩
  · obtain ⟨y,hy,h⟩ := restart_of_hit l R q hq s hg hr hs
    exact ⟨y,Or.inl hy,h⟩
  · obtain ⟨y,hy,h⟩ := move_of_hit l R q hq s hg b hm hs
    exact ⟨y,Or.inr (Or.inl ⟨quiet_of_failure l R q hq s hg h₀,hy⟩),h⟩
  · have hf : Sheet.Fixed (R.plan l q hq) b (liftBoard l s) :=
      ⟨quiet_of_failure l R q hq s hg h₀,no_move_of_failure l R q hq s hg b h₁⟩
    exact ⟨s,Or.inr (Or.inr ⟨hf,rfl⟩),rfl,fun j ↦ (hs.1 j).trans (Nat.le_add_right ..),
      fun i j ↦ (hs.2 i j).trans (Nat.le_add_right ..)⟩

end ValueSearch

end

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface
open scoped Classical

variable {X : Type} {g : X → ℕ}

def liveTop (top g i : ℕ) := top+i*(g+3)

theorem liveTop_step (top g i : ℕ) :
    liveTop top g (i+1) = liveTop top g i + (g+3) := by
  simp only [liveTop,Nat.succ_mul,add_assoc]

end ValueSearch

end

/-!
# The logical interface between the physical loop and its certificate

The predicate Ready is produced by the bounded guide. It contains no
programs and supplies no output scalars. Only its proof invariant is
used when certifying the uniform loop.
-/

noncomputable section
set_option autoImplicit false

namespace ValueSearch

open Cost RCost MvPolynomial WeightedCube.Carrier Weighted.Gauss
open WScaling.Change WScaling.Change.Search WScaling.Interface WSlope.Global
open scoped Classical

variable {K k L Γ : Type} [Field K] [Field k] [Field L] [LinearOrderedCommGroupWithZero Γ]
    (H : K → ℕ) [Work H k] {u : Valuation L Γ} {res : Data u k} {T : L}
    (l : Series res T) [Algebra k L] {n d limit width b m prec : ℕ}

structure Ready (d b limit width : ℕ) (degree : ℕ → ℕ)
    (q : Family n prec k) (guard : Guard n k) (g m steps : ℕ)
    (out : (Fin n → k) → Refs n limit → Prop) : Prop where
  pos : 1 ≤ d
  deg : PerDegree d q
  standard : ∀ i : Slots n limit, d * degree (cuts i).card < g
  extended : d*b < g
  proof : ∃ inv : ℕ → Board n limit m k → Prop,
    inv 0 (fresh m guard.start (fun _ ↦ ∅)) ∧
    (∀ i, i ≤ steps → ∀ s, inv i s → ∀ j, (s.anchor.refs j).card ≤ width) ∧
    (∀ i, i < steps → ∀ s, inv i s → ∀ v,
      roundTrial H l d b width degree q guard g s v →
      ∀ top, Fits H s top → ∃ y, v = packBoard H y ∧ inv (i+1) y ∧ Fits H y (top+(g+3))) ∧
    ∀ s, inv steps s → out s.anchor.center s.anchor.refs

variable {H l}

def refOf (R : Refs n limit) (j : ℕ) (e : Block j (Fin n)) : Finset (Fin n) :=
  if hj : j ≤ limit then R ⟨⟨j,Nat.lt_succ_of_le hj⟩,e⟩ else ∅

theorem cuts_of {j : ℕ} (hj : j ≤ limit) (e : Block j (Fin n)) :
    cuts (n := n) (w := limit) ⟨⟨j,Nat.lt_succ_of_le hj⟩,e⟩ = labels e := by
  ext i
  simp [cuts,labels]

def exportSetting (a : ℕ) (θ : Fin n → k) (R : Refs n limit) : Setting n k :=
  specific a θ (refOf R)

variable {I : Type} [Fintype I] [DecidableEq k] [DecidableEq I]
    {a : ℕ} {f : I → WSlope.Test (Local a d) k}
    {store : Stored n a d (WScaling.Change.Rows f) k}
    {R : Layout n d L k} {q : Family n store.prec k}
    {hq : PerDegree d q} {ha : algebraMap k L = l.base} {hp : 0 < store.prec}
    (Z : Pooled R l q hq ha hp a)

def finalGoal (f : I → WSlope.Test (Local a d) k)
    (store : Stored n a d (WScaling.Change.Rows f) k)
    (θ : Fin n → k) (R : Refs n limit) : Prop :=
  Outcome f store (exportSetting a θ R)

variable [Infinite k]

theorem certificate {g : ℕ}
    (he : Evaluates q (recall store).sample)
    (hg : R.grid = gridSet H g)
    (hz : extra (R.plan (l.ramified R.height) q hq) (degreeCap Z)
      (copies n store.prec R.limit d (degreeCap Z) (unitCount Z)) < R.grid.card) :
    Ready H (l.ramified R.height) d (degreeCap Z) R.limit R.width R.B q R.guards g
      (copies n store.prec R.limit d (degreeCap Z) (unitCount Z))
      (maxSteps n store.prec R.limit d (degreeCap Z) (unitCount Z) R.height)
      (finalGoal f store) := by
  let l' := l.ramified R.height
  let P := R.plan l' q hq
  let b := degreeCap Z
  let m := copies n store.prec R.limit d b (unitCount Z)
  let steps := maxSteps n store.prec R.limit d b (unitCount Z) R.height
  have hcard : R.grid.card = g := by rw [hg,grid_card]
  refine ⟨R.positive,hq,fun i ↦ (grid_observer R i).trans_eq hcard,
    (grid_covers R l' q hq hz).trans_eq hcard,?_⟩
  obtain ⟨list,hd,⟨G⟩⟩ := bounded_guide Z he
  obtain ⟨prices,ht⟩ := clock_bound G
  let inv (i : ℕ) (s : Board n R.limit m k) :=
    Sheet.Healthy P b (liftBoard l' s) prices (steps-i)
  refine ⟨inv,?_,?_,?_,?_⟩
  · exact Sheet.initial P b prices (R.initial l') (R.legal l' q hq)
      (ht.trans (tokens_le R l' q hq)) (workload_le R l' q hq b m) le_rfl
  · intro i _ s hs j
    exact (hs.1.first.size j).trans (R.small j)
  · intro i hi s hs v hv top hfit
    obtain ⟨y,hy,hy',hbound⟩ := round_step l' R q hq s hg b hv hfit
    refine ⟨y,hy',?_,hbound⟩
    have hs' : Sheet.Healthy P b (liftBoard l' s) prices (steps-(i+1)+1) := by
      have he : i < steps := hi
      rw [show steps-(i+1)+1 = steps-i by omega]
      exact hs
    exact Sheet.next P b _ _ prices R.small hs' hy
  · intro s hs
    have h₀ : Sheet.Healthy P b (liftBoard l' s) prices 0 := by
      simpa only [inv,steps,b,Nat.sub_self] using hs
    apply pooled_specific G (refOf s.anchor.refs) s.anchor.center (liftBoard l' s)
      prices h₀ hz (rows_le R l' q hq b) hd (room Z) rfl
    intro j hj e
    have h : j ≤ R.limit := (hj.trans Z.cover).trans ((Z.mono (Nat.zero_le _)).trans Z.deep)
    exact ⟨⟨⟨j,Nat.lt_succ_of_le h⟩,e⟩,cuts_of h e,dif_pos h⟩

end ValueSearch

end
