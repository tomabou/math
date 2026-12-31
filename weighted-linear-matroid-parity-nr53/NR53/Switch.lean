import NR53.OrdinaryComplete
import NR53.UpdateCode

/-! Address each column in the union of all real columns and unit
columns. The roster compactly describes the basis at the same time. -/
set_option autoImplicit false
noncomputable section
namespace NR53.Ordinary
open Finset Matrix Elim
variable {F : Type} [Field F] {r p b : ℕ} {A : Mat F r p}
  {J K : Selection p} {S T : Selection r}
  {a a' : Roster} {o : Order J S a} {q : Order K T a'}

section

def axisId : Ground r p → ℕ
  | .inl (i,b) => 2*i.val+leg b
  | .inr i => 2*p+i.val

theorem axisId_inj : Function.Injective (axisId (r := r) (p := p)) := by
  have w (i : Fin p) (b : Bool) : 2*i.val+leg b < 2*p := by
    cases b <;> simp [leg]; omega
  rintro (⟨i,b⟩|i) (⟨j,c⟩|j) h
  · simp only [axisId] at h
    have u : i.val = j.val ∧ b = c := by cases b <;> cases c <;> simp [leg] at * <;> omega
    rw [Fin.ext u.1,u.2]
  · simp only [axisId] at h
    have := w i b;omega
  · simp only [axisId] at h
    have := w j c;omega
  · simp [axisId] at h; rw [Fin.ext h]

def basisId (p : ℕ) (a : Roster) (i : ℕ) :=
  if i < 2*a.1.1 then 2*a.1.2 (i/2)+i%2 else 2*p+a.2.1.2 (i-2*a.1.1)

theorem Order.basisId_eq (o : Order J S a) (i : Fin r) :
    basisId p a i.val = axisId (old o.basisOrder i) := by
  obtain ⟨k,rfl⟩ := o.basisOrder.surjective i
  rw [old,Function.comp_apply,Equiv.symm_apply_apply]
  rcases k with ⟨k,c⟩|k
  · let t := 2*(o.pairs k).val+leg c
    change basisId p a t = 2*k.val.val+leg c
    have z := (o.pairs k).isLt
    have y : t < 2*a.1.1 ∧ t/2 = (o.pairs k).val ∧ t%2 = leg c := by
      cases c <;> simp [t,leg]; omega
    rw [basisId,ite_eq_left y.1,y.2.1,o.atPair,y.2.2]
  · change basisId p a (2*a.1.1+(o.units k).val) = 2*p+k.val.val
    rw [basisId,ite_eq_right (by omega),Nat.add_sub_cancel_left,o.atUnit]

def contains (p : ℕ) (v : Answer) (j : ℕ) :=
  if j < 2*p then v.1 (j/2) else v.2 (j-2*p)

variable {x : Input F}
def pairsAt (x : Input F) (v : Answer) := x.decode v.1
def unitsAt (x : Input F) (v : Answer) := singles (x,v)

omit [Field F] in
theorem contains_iff (x : Input F) (v : Answer) (k : Ground x.rows x.pairs) :
    contains x.pairs v (axisId k) = true ↔ keeps (pairsAt x v) (unitsAt x v) k := by
  rcases k with ⟨i,c⟩|i
  · have y : 2*i.val+leg c < 2*x.pairs ∧ (2*i.val+leg c)/2 = i.val := by
      have := i.isLt;cases c <;> simp [leg];omega
    simp [contains,axisId,y.1,y.2,keeps,pairsAt,Input.decode]
  · simp [contains,axisId,keeps,unitsAt,singles]

end

/-! A forward and reverse scan give precisely the two lists of
changed positions. There is one entry for each changed axis. -/
section

def missing (o : Order J S a) (K : Selection p) (T : Selection r) :=
  (survivors o.basisOrder K T)ᶜ

theorem missing_iff (i : Fin r) :
    i ∈ missing o K T ↔ ¬keeps K T (old o.basisOrder i) := by simp [missing]

theorem missing_size (o : Order J S a) (K : Selection p) (T : Selection r) :
    (missing o K T).card = 2*(J \ K).card + (S \ T).card := by
  have f : Function.Injective (lost J K S T) := by
    rintro (⟨i,b⟩|i) (⟨j,c⟩|j) h <;> simp [lost] at h ⊢ <;> exact h
  have h : missing o K T = univ.image (o.basisOrder ∘ lost J K S T) := by
    ext i;rw [missing,mem_compl,outside]
    simp only [mem_image,mem_univ,true_and]
  rw [h,card_image_of_injective _ (o.basisOrder.injective.comp f),card_univ]
  simp only [LocalAxes,Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe]
  ring

def removes (p : ℕ) (a : Roster) (v : Answer) (i : ℕ) :=
  !(contains p v (basisId p a i))

def difference (r p : ℕ) (a : Roster) (v : Answer) :=
  enumerate (removes p a v) r

variable {x : Input F} {u v : Answer}

omit [Field F] in
theorem diff_list (o : Order (pairsAt x u) (unitsAt x u) a) (v : Answer) (b : ℕ)
    (e : (missing o (pairsAt x v) (unitsAt x v)).card = b) :
    (difference x.rows x.pairs a v).1 = b ∧
    ∃ g : Fin b → Fin x.rows, Labels (missing o (pairsAt x v) (unitsAt x v)) g ∧
      Chart.Points (difference x.rows x.pairs a v).2 g := by
  have d (i : Fin x.rows) : i ∈ missing o (pairsAt x v) (unitsAt x v) ↔
      removes x.pairs a v i.val = true := by
    simp only [missing_iff,removes,o.basisId_eq, Bool.not_eq_true',← Bool.not_eq_true,
      contains_iff]
  obtain ⟨l,g,y,h⟩ := (enumerate_spec _ _).named d e
  exact ⟨l,g,y,fun i => (h i).symm⟩

end

/-! The simultaneous change can use an arbitrary bijection between
the outgoing and incoming lists. The final order is recovered by
taking the inverse address table. -/
section

structure Switch (o : Order J S a) (q : Order K T a') (b : ℕ) where
  remove : Fin b → Fin r
  put : Fin b → Fin r
  left : Labels (missing o K T) remove
  right : Labels (missing q J S) put
  sub : T ⊆ S

namespace Switch
variable (g : Switch o q b)

def entered (k : Fin b) := old q.basisOrder (g.put k)

def fromList (i : Fin r) (h : i ∈ missing o K T) := ((g.left.range i).mp h).choose
theorem fromList_eq (i : Fin r) (h : i ∈ missing o K T) :
    g.remove (g.fromList i h) = i := ((g.left.range i).mp h).choose_spec

def destination (i : Fin r) : Ground r p :=
  if h : i ∈ missing o K T then g.entered (g.fromList i h) else old o.basisOrder i

theorem enters (k : Fin b) : g.destination (g.remove k) = g.entered k := by
  have m := g.left.member k
  rw [destination,dite_eq_left m,g.left.inj (g.fromList_eq _ m)]

theorem stays (i : Fin r) (h : i ∉ missing o K T) :
    g.destination i = old o.basisOrder i := by rw [destination,dite_eq_right h]

theorem real (k : Fin b) : ∃ u : Fin p × Bool, g.entered k = .inl u := by
  have a := ((missing_iff _).mp (g.right.member k))
  have t := old_mem q.basisOrder (g.put k)
  change ¬keeps J S (g.entered k) at a
  change keeps K T (g.entered k) at t
  rcases a' : g.entered k with u|u
  · exact ⟨u,rfl⟩
  · rw [a'] at a t
    exact (a (g.sub t)).elim

theorem present (i : Fin r) : ∃ j, g.destination j = old q.basisOrder i := by
  by_cases h : i ∈ missing q J S
  · obtain ⟨k,rfl⟩ := (g.right.range _).mp h
    exact ⟨_,g.enters k⟩
  · have e : keeps J S (old q.basisOrder i) := Classical.byContradiction fun z => h ((missing_iff _).mpr z)
    obtain ⟨l,w⟩ := range_ids.mpr e
    have j : old o.basisOrder (o.basisOrder l) = old q.basisOrder i := by rw [old,Function.comp_apply,Equiv.symm_apply_apply,w]
    have u : o.basisOrder l ∉ missing o K T := by
      rw [missing_iff,not_not,j]
      exact old_mem _ _
    exact ⟨_,(g.stays _ u).trans j⟩

theorem aligned : ∃ f : Equiv.Perm (Fin r), ∀ i, g.destination (f i) = old q.basisOrder i := by
  choose f h using g.present
  have a : Function.Injective f := by
    intro i j b
    exact old_inj _ (by rw [← h,← h,b])
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp a),h⟩

theorem destination_inj : Function.Injective g.destination := by
  obtain ⟨e,h⟩ := g.aligned
  intro u v w
  obtain ⟨i,rfl⟩ := e.surjective u
  obtain ⟨j,rfl⟩ := e.surjective v
  rw [h,h] at w
  exact congrArg e (old_inj _ w)

end Switch

end

end NR53.Ordinary
