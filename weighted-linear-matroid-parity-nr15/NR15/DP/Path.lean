import NR15.DP.Last

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR15.DP
open Finset
variable {F : Type} [Field F] {P Q D E R V S : Finset ℕ} {A : Columns F}
    {x y a b c d θ φ f : Col F} {s t : F} {i j : ℕ}

theorem inside_insert (ni : i ∉ P) (v : a i ≠ 0)
    (ha : ∀ j ∈ insert i P, A j i = 0) :
    Inside A f a t (insert i P) ↔ Inside A f (A i) (f i) P := by
  constructor
  · intro h x z hv hu
    let s := -(t * z + read P x a) / a i
    have w := h (Function.update x i s) z
      (by
        intro j hj
        rw [read_update ni,ha _ hj,mul_zero,zero_add]
        rcases mem_insert.mp hj with rfl|g
        · exact hu
        · exact hv _ g)
      (by rw [read_update ni,show s * a i = _ from div_mul_cancel₀ _ v]; ring)
    refine ⟨w.1,fun j hj => ?_⟩
    have e := w.2 _ (mem_insert_of_mem hj)
    rwa [Function.update_of_ne (show j ≠ i from fun g => ni (g ▸ hj))] at e
  intro h x z hv hu
  have e (j) (hj : j ∈ insert i P) : f j * z + read P x (A j) = 0 := by
    have w := hv j hj
    rwa [read_insert ni,ha j hj,mul_zero,zero_add] at w
  obtain ⟨rfl,hx⟩ := h x z (fun j hj => e j (mem_insert_of_mem hj)) (e _ (mem_insert_self _ _))
  rw [mul_zero,zero_add,read_insert ni,hx.left,add_zero] at hu
  refine ⟨rfl,fun j hj => ?_⟩
  rcases mem_insert.mp hj with rfl|g
  · exact (mul_eq_zero.mp hu).resolve_right v
  exact hx j g

/-- Follow the last internal nonzero row until no internal row remains. -/
inductive Chain (D : Finset ℕ) (A : Columns F) : Col F → Finset ℕ → Prop where
  | done {a : Col F} (zero : Vanish D a) : Chain D A a ∅
  | step {a : Col F} {i : ℕ} {P : Finset ℕ} (mem : i ∈ D) (active : a i ≠ 0)
      (last : ∀ j ∈ D, i < j → a j = 0)
      (tail : Chain D A (A i) P) : Chain D A a (insert i P)

theorem Chain.early (h : Chain D A a P) (g : Triangle R V A) (dr : D ⊆ R) (dv : D ⊆ V)
    (last : ∀ j ∈ D, i ≤ j → a j = 0) : Early P i := by
  induction h generalizing i with
  | done => exact fun j hj => False.elim (notMem_empty _ hj)
  | @step a k P hk v _ _ ih =>
    have lt : k < i := lt_of_not_ge fun u => v (last _ hk u)
    have q := ih (i:=k) (fun j hj => g _ (dv hk) _ (dr hj))
    intro j hj
    rcases mem_insert.mp hj with rfl|z
    · exact lt
    · exact lt_trans (q _ z) lt

theorem Chain.best (h : Chain D A a P) (g : Triangle R V A) (dr : D ⊆ R) (dv : D ⊆ V)
    (live : Alive R V A) (k : Bound R D A θ f) (u : Line R D θ a t)
    (w : Present R a) : Best D (Inside A f a t) P := by
  induction h generalizing t with
  | @done c z =>
    obtain ⟨i,hi,ne⟩ := w
    have ni : i ∉ D := fun y => ne (z _ y)
    have nt : t ≠ 0 := fun e => ne (by rw [u i hi ni,e,zero_mul])
    refine ⟨empty_subset _,Inside.base.mpr nt,?_⟩
    intro Q sub ok j hj
    have s := ok.below g (sub.trans dr) (sub.trans dv) (i:=0) (fun p hp _ => z _ (sub hp))
    exact False.elim ((Nat.not_lt_zero _) (s _ hj))
  | @step c i P hi v last tail ih =>
    have hv := dv hi
    have hr := dr hi
    have bt := ih (k _ hi) (live _ hv)
    have l := tail.early g dr dv (i:=i) (fun j hj => g _ hv _ (dr hj))
    refine ⟨insert_subset hi bt.sub,(inside_insert l.notMem v
      (l.zero g hr hv (bt.sub.trans dv))).mpr bt.ok,?_⟩
    intro Q sub ok
    have leq := ok.below g (sub.trans dr) (sub.trans dv) (i:=i+1)
      (fun j hj hj' => last _ (sub hj) hj')
    by_cases e : i ∈ Q
    · have eq : Q.erase i ⊆ D := (erase_subset ..).trans sub
      have iq := insert_erase e
      have o := (inside_insert leq.erase.notMem v
        (leq.erase.zero g hr hv (eq.trans dv)) (f:=f) (t:=t)).mp (iq.symm ▸ ok)
      exact (bt.top _ eq o).insert l.notMem
    · exact Covers.first (mem_insert_self ..) e
        (fun j hj => lt_of_le_of_ne (Nat.le_of_lt_succ (leq _ hj)) (fun b => e (b ▸ hj)))

theorem chain_ex (g : Triangle R V A) (dr : D ⊆ R) (dv : D ⊆ V) (a : Col F) :
    ∃ P, Chain D A a P := by
  classical
  suffices ∀ (n : ℕ) (c : Col F), (∀ j ∈ D, n ≤ j → c j = 0) → ∃ P, Chain D A c P by
    apply this (D.sup id + 1)
    exact fun j hj l => False.elim ((Nat.not_succ_le_self _) (l.trans (le_sup (f:=id) hj)))
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro c hn
    by_cases z : Vanish D c
    · exact ⟨∅,.done z⟩
    let E := D.filter (fun j => c j ≠ 0)
    have e : E.Nonempty := by
      by_contra w
      exact z fun i hi => by_contra fun t => w ⟨i,mem_filter.mpr ⟨hi,t⟩⟩
    let i := E.max' e
    have hi : i ∈ E := max'_mem ..
    obtain ⟨d,v⟩ := mem_filter.mp hi
    obtain ⟨P,u⟩ := ih i (lt_of_not_ge fun l => v (hn i d l)) (A i)
      (fun j hj => g _ (dv d) _ (dr hj))
    refine ⟨insert i P,.step d v ?_ u⟩
    exact fun j hj l => by_contra fun w =>
      l.not_ge (E.le_max' j (mem_filter.mpr ⟨hj,w⟩))

end NR15.DP
