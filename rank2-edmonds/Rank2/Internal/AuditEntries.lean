import Rank2.Internal.AuditTree

/-! Symbolic execution of table construction. The arbitrary enumeration used
here is internal to the proof and has no dependence on the input field. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Audit

abbrev Fragment (A B : Wire) := ∀ n : ℕ, A (Fin n) → Tree B n

variable {A B : Wire} {I : Type} {K : Type} [Field K] [DecidableEq K]

def Sound (h : K → ℕ) (p : Code A B) (F : Fragment A B) : Prop :=
  ∀ n (x : Fin n → K) (a : A (Fin n)), Tree.Valid h (F n a) x (p.run h (relabel x A a))

open scoped Classical

def entries (F : I → Fragment A B) : (l : List I) → Fragment A (Table {i // i ∈ l} B)
  | [],_,_ => .ret fun i => False.elim (by simpa using i.property)
  | i::l,n,a =>
    (F i n a).bind fun k e z =>
      (entries F l k (relabel e A a)).bind fun _ u w =>
        .ret fun j => if hj : j.val = i then relabel u B z else
          w ⟨j.val,(List.mem_cons.mp j.property).resolve_left hj⟩

variable [Fintype I]

def partialRun {V : Type} (f : I → Run V) (l : List I) : Run ({i // i ∈ l} → V) :=
  ⟨fun i => (f i.val).val, ∑ i ∈ l.toFinset, ((f i).work+2),
    Finset.univ.sup fun i => (f i).peak⟩

theorem entries_sound (h : K → ℕ) {p : I → Code A B} {F : I → Fragment A B}
    (hp : ∀ i, Sound h (p i) (F i)) (l : List I) (hl : l.Nodup)
    (n : ℕ) (x : Fin n → K) (a : A (Fin n)) :
    Tree.Valid h (entries F l n a) x (partialRun (fun i => (p i).run h (relabel x A a)) l) := by
  induction l generalizing n with
  | nil =>
    rw [entries]
    exact Tree.Valid.ret (by funext i; simpa using i.property)
  | cons i l ih =>
    obtain ⟨hi,hd⟩ := List.nodup_cons.mp hl
    rw [entries]
    let f := fun i => (p i).run h (relabel x A a)
    let u : Run (Table {j // j ∈ i :: l} B K) := (f i).bind fun _ =>
      (partialRun f l).bind fun _ => Run.pure (fun j => (f j.val).val)
    have hu : Within u (partialRun f (i::l)) := by
      refine ⟨rfl,?_,?_⟩
      · simp only [u,Run.bind,Run.pure,partialRun,List.toFinset_cons,
          Finset.sum_insert (by simpa using hi : i ∉ l.toFinset)]
        omega
      · simp only [u,Run.bind,Run.pure,partialRun,max_le_iff]
        exact ⟨Finset.le_sup (f := fun i => (f i).peak) (Finset.mem_univ i),
          le_rfl,Nat.zero_le _⟩
    refine Tree.Valid.trans ?_ hu
    apply (hp i _ x a).bind
    intro k e y z he hz
    have ht := ih hd k y (relabel e A a)
    rw [relabel_comp,he] at ht
    apply ht.bind
    intro k' e' y' z' he' hz'
    apply Tree.Valid.ret
    funext j
    change relabel y' B (if hj : j.val = i then relabel e' B z else
      z' ⟨j.val,(List.mem_cons.mp j.property).resolve_left hj⟩) = (f j.val).val
    split
    · next hj => rw [relabel_comp,he',hj]; exact hz
    · next hj => exact congrFun hz' ⟨j.val,(List.mem_cons.mp j.property).resolve_left hj⟩

def tableF (F : I → Fragment A B) : Fragment A (Table I B) :=
  fun n a => (entries F Finset.univ.toList n a).bind fun _ _ w =>
    .ret fun i => w ⟨i,by simp⟩

theorem tableF_sound (h : K → ℕ) {p : I → Code A B} {F : I → Fragment A B}
    (hp : ∀ i, Sound h (p i) (F i)) : Sound h (.tab p) (tableF F) := by
  intro n x a
  let f := fun i => (p i).run h (relabel x A a)
  let u := (partialRun f Finset.univ.toList).bind fun _ => Run.pure ((Run.tab f).val)
  have hu : Within u (Run.tab f) := by
    refine ⟨rfl,?_,?_⟩ <;> simp [u,Run.tab,Run.pure,partialRun]
  rw [tableF,Code.run]
  refine Tree.Valid.trans ?_ hu
  apply (entries_sound h hp Finset.univ.toList (Finset.nodup_toList _) n x a).bind
  intro k e y z he hz
  exact Tree.Valid.ret (funext fun i => congrFun hz ⟨i,by simp⟩)

end Rank2.Audit
