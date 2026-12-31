import Rank2.Forest.Restrict
import Rank2.Forest.RankOne

/-!
# A forest state

Trees partition the active vertices. Unselected trees must carry one
of the four recorded obstructions. All selected trees have their two
pivot positions, including trees whose costly exterior check is skipped.
-/
set_option autoImplicit false
noncomputable section
namespace Rank2.Forest
open Internal

variable {m : ℕ} {K H J I : Type} [Field K]

inductive Obstruction (D B : Support m) (T : Tree B)
    (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K) : Prop where
  | two : RankTwo B (actual R) → Obstruction D B T C b R
  | self {i : Fin m} : B i = true → Witness C (actual R) i i → Obstruction D B T C b R
  | probe (c : J) : ¬Local (T.predicted C b) C (actual R c) B → Obstruction D B T C b R
  | retained (W : Support m) (U : Tree W) (c : J) : Inside W B → Live W (actual R c) →
      U.Oriented C (actual R c) →
      ¬Local (U.predicted C (actual R c)) C (actual R c) W → Obstruction D B T C b R
  | external {i j : Fin m} : B i = true → D j = true → B j = false →
      Exterior C (actual R) i j → (orient C b i j = 0 ∨ orient C b j i = 0) →
      Obstruction D B T C b R

theorem Obstruction.excludes {D B : Support m} {T : Tree B} {C : Mid m K}
    {a : Left m K} {b : Right m K} {R : Matrix (Line m) J K}
    (h : Obstruction D B T C b R) (ho : T.Oriented C b)
    (hi : Inside B D) (ht : Tests D a C b (actual R)) :
    ∀ i, B i = true → row a i = 0 := by
  cases h with
  | two he => exact ho.rank_exclude hi ht he
  | self hm he => exact ho.block_exclude hi ht hm he
  | probe c he => exact ho.failed_probe hi ht c he
  | retained W U c hw hl hu he =>
    have hs : Inside W D := fun i hi' => hi i (hw i hi')
    have hloc (z : J) : Local a C (actual R z) W :=
      local_rescale (ht.probes z) hs (x := 1) (y := 1) (by simp) (by simp)
    have hw' : Tests W a C (actual R c) (actual R) := ⟨hl,hloc c,hloc⟩
    have hz := hu.failed_probe (fun _ h => h) hw' c he U.root U.mem
    intro i hi'
    by_contra hne
    exact ho.all hi ht hi' hne U.root (hw U.root U.mem) hz
  | @external i j hm hd hn he hz =>
    exact ho.outer_exclude hi ht hm hd (fun e => by subst j; rw [hm] at hn; contradiction) he hz

structure Atlas (m : ℕ) (H : Type) where
  active : Support m
  passive : Support m
  blocked : Support m
  set : H → Support m
  tree : ∀ i, Tree (set i)
  selected : H → Bool
  outPivot : H → Line m
  inPivot : H → Line m

namespace Atlas
variable (F : Atlas m H)

abbrev Chosen := {i // F.selected i = true}

def pieces (C : Mid m K) (b : Right m K) (i : F.Chosen) :=
  canonical (F.set i) ((F.tree i).predicted C b) b (F.outPivot i) (F.inPivot i)

def Q [Fintype H] (C : Mid m K) (b : Right m K) :=
  projection (F.pieces C b) F.passive F.blocked

structure Valid (C : Mid m K) (b : Right m K) (R : Matrix (Line m) J K) : Prop where
  live : Live F.active b
  zeroRight : ∀ i, F.active i = false → ∀ j c, R (i,j) c = 0
  passive : Apart F.passive F.active
  blocked : Apart F.blocked F.active
  separate : Apart F.passive F.blocked
  exhausted : ∀ i, F.active i = false → F.passive i = true ∨ F.blocked i = true
  cover : ∀ i, F.active i = true → ∃ t, F.set t i = true
  inside : ∀ t, Inside (F.set t) F.active
  apart : ∀ t t', t ≠ t' → Apart (F.set t) (F.set t')
  oriented : ∀ t, (F.tree t).Oriented C b
  pivot : ∀ t : F.Chosen, F.set t (F.outPivot t).1 = true ∧
    ((F.tree t).predicted C b) () (F.outPivot t) ≠ 0
  input : ∀ t : F.Chosen, F.set t (F.inPivot t).1 = true ∧ b (F.inPivot t) () ≠ 0
  line : ∀ t : F.Chosen, OnLine (F.set t) b (actual R)
  closed : ∀ t, F.selected t = false → Obstruction F.active (F.set t) (F.tree t) C b R

variable {F} {C : Mid m K} {b : Right m K} {a : Left m K} {R : Matrix (Line m) J K}

theorem Valid.normal (h : F.Valid C b R) (i : F.Chosen) : (F.pieces C b i).Normal :=
  canonical_normal ((F.tree i).predicted_support C b) (h.pivot i).1 (h.input i).1
    (h.pivot i).2 (h.input i).2

theorem Valid.passive_disjoint (h : F.Valid C b R) (t : H) :
    Apart F.passive (F.set t) :=
  Apart.symm (fun i hi => h.passive.symm i (h.inside t i hi))

theorem Valid.blocked_disjoint (h : F.Valid C b R) (t : H) :
    Apart F.blocked (F.set t) :=
  Apart.symm (fun i hi => h.blocked.symm i (h.inside t i hi))

variable [Fintype H]

omit [Fintype H] in
theorem Valid.family (h : F.Valid C b R) :
    DisjointFamily (F.pieces C b) F.passive F.blocked :=
  ⟨fun i j e => h.apart i j (fun he => e (Subtype.ext he)),
    fun i => h.passive_disjoint i,fun i => h.blocked_disjoint i,h.separate,
    fun i => (h.normal i).toSupported⟩

theorem Valid.blocked_erased (h : F.Valid C b R) :
    F.Q C b * mask F.blocked K = 0 := by
  rw [Q,projection,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,Matrix.add_mul,
    mask_orth h.separate,mask_idem,Matrix.sum_mul,
    Finset.sum_eq_zero (fun i _ => (h.family.supported i).erased (h.family.bad i).symm)]
  simp

theorem Valid.selected_erased (h : F.Valid C b R) (ht : Tests F.active a C b (actual R))
    (t : F.Chosen) : a * F.Q C b * mask (F.set t) K = 0 := by
  obtain ⟨x,hx⟩ := (h.oriented t).predict (h.inside t) ht
  have hrow : a * mask (F.set t) K = x • (F.pieces C b t).a := by
    ext u ⟨i,j⟩
    rw [mul_mask]
    cases hi : F.set t i
    · simp [pieces,canonical,Tree.predicted,hi]
    · simp only [↓reduceIte,Matrix.smul_apply,smul_eq_mul]
      exact congrArg (fun z : Cov K => z u j) (hx i hi)
  let c := F.pieces C b t
  have hn : c.Normal := h.normal t
  change a * mask c.supp K = x • c.a at hrow
  have he : mask c.supp K * (mask c.supp K - c.output) = mask c.supp K - c.output := by
    rw [Matrix.mul_sub,mask_idem,(h.normal t).toSupported.keeps]
  change a * F.Q C b * mask c.supp K = 0
  rw [Matrix.mul_assoc,Q,h.family.right]
  change a * (mask c.supp K - c.output) = 0
  calc
    _ = a * mask c.supp K * (mask c.supp K - c.output) := by rw [Matrix.mul_assoc,he]
    _ = 0 := by rw [hrow,Matrix.smul_mul,hn.left_kills,smul_zero]

theorem Valid.excluded_erased (h : F.Valid C b R) (ht : Tests F.active a C b (actual R))
    (t : H) (ht' : F.selected t = false) : a * F.Q C b * mask (F.set t) K = 0 := by
  have hz := (h.closed t ht').excludes (h.oriented t) (h.inside t) ht
  have ha : a * mask (F.set t) K = 0 := by
    ext u ⟨i,j⟩
    rw [mul_mask]
    cases hi : F.set t i
    · rfl
    · exact congrArg (fun z : Cov K => z u j) (hz i hi)
  have hh (i : F.Chosen) : (F.pieces C b i).output * mask (F.set t) K = 0 :=
    (h.family.supported i).erased (h.apart i t (by
      intro he
      have hs := i.property
      rw [he,ht'] at hs
      contradiction))
  rw [Matrix.mul_assoc,Q,projection,Matrix.sub_mul,Matrix.one_mul,Matrix.add_mul,
      Matrix.add_mul,mask_orth (h.passive_disjoint t),mask_orth (h.blocked_disjoint t),
      Matrix.sum_mul,Finset.sum_eq_zero (fun i _ => hh i),zero_add,zero_add,sub_zero,ha]

theorem Valid.kills (h : F.Valid C b R) (ht : Tests F.active a C b (actual R)) :
    a * F.Q C b = 0 := by
  ext u ⟨i,j⟩
  have hh : ∃ B, B i = true ∧ a * F.Q C b * mask B K = 0 := by
    cases hi : F.active i
    · rcases h.exhausted i hi with he|he
      · exact ⟨F.passive,he,by rw [Matrix.mul_assoc,Q,h.family.erase',Matrix.mul_zero]⟩
      · exact ⟨F.blocked,he,by rw [Matrix.mul_assoc,h.blocked_erased,Matrix.mul_zero]⟩
    · obtain ⟨t,e⟩ := h.cover _ hi
      cases hs : F.selected t
      · exact ⟨_,e,h.excluded_erased ht t hs⟩
      · exact ⟨_,e,h.selected_erased ht ⟨t,hs⟩⟩
  obtain ⟨B,hB,hz⟩ := hh
  have e := congrArg (fun z : Left m K => z u (i,j)) hz
  simpa only [mul_mask,hB,↓reduceIte] using e

end Atlas
end Rank2.Forest
