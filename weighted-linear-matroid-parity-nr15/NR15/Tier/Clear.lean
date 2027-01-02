import NR15.Tier.Factor
import Mathlib.Data.Fintype.Prod

/-!
Cancel leading outer products below the current first nonzero price.
This lemma replaces a simultaneous choice of adapted dual bases.
-/
set_option autoImplicit false
noncomputable section
namespace NR15.Tier.Factorization
open Finset
variable {F L : Type} [Field F] [DecidableEq L]
  {s : Finset L} {key : L → ℤ} {side : L → Bool} {f : L → Atom L F}
  {x y : L}

omit [DecidableEq L] in
theorem collision {M : Type} [AddCommMonoid M] {g : L → M}
    (zero : ∑ i ∈ s, g i = 0) {z : L} (hz : z ∈ s) (nz : g z ≠ 0) :
    ∃ w ∈ s, w ≠ z ∧ g w ≠ 0 := by
  by_contra! h
  exact nz ((sum_eq_single_of_mem z hz h).symm.trans zero)

theorem pair_hit (a : First key s f x y) (own : Owns key side s f)
    (inj : Function.Injective key)
    (zero : Value s f x y = 0) (nz : ∃ z ∈ s, (f z).atPair x y ≠ 0) :
    x ∈ s ∧ y ∈ s ∧ side x = false ∧ side y = true ∧
    (f x).atPair x y ≠ 0 ∧ (f y).atPair x y ≠ 0 := by
  obtain ⟨z,hz,p⟩ := nz
  obtain ⟨u,hu,e,q⟩ := collision (g := fun i => (f i).atPair x y) zero hz p
  rcases a.hit own inj hz p with ⟨rfl,t⟩|⟨rfl,t⟩ <;>
    rcases a.hit own inj hu q with ⟨rfl,v⟩|⟨rfl,v⟩ <;> grind

theorem adjust_keep (inj : Function.Injective key)
    (rx : Lead key (f x).r x) (cy : Lead key (f y).c y)
    (a : F) (i j : L) (lt : key i + key j ≤ key x + key y)
    (e : (i,j) ≠ (x,y)) (z : L) :
    (adjust f x y a z).atPair i j = (f z).atPair i j := by
  have u : (f x).r i = 0 ∨ (f y).c j = 0 := by
    by_cases n : key i < key x
    · exact Or.inl (rx.zero n)
    by_cases m : key j < key y
    · exact Or.inr (cy.zero m)
    exact False.elim (e (Prod.ext (inj (show key i = key x by omega)) (inj (show key j = key y by omega))))
  unfold adjust
  split_ifs <;> subst_vars <;> rcases u with h|h <;> simp [Atom.atPair,h]

theorem adjust_cancel (a : First key s f x y) (own : Owns key side s f)
    (inj : Function.Injective key) (zero : Value s f x y = 0) :
    ∃ t : F, Owns key side s (adjust f x y t) ∧
      Value s (adjust f x y t) = Value s f ∧
      (∀ z ∈ s, (adjust f x y t z).atPair x y = 0) ∧
      ∀ i j, key i + key j ≤ key x + key y → (i,j) ≠ (x,y) →
        ∀ z, (adjust f x y t z).atPair i j = (f z).atPair i j := by
  by_cases nz : ∃ z ∈ s, (f z).atPair x y ≠ 0
  · obtain ⟨hx,hy,u,v,p,q⟩ := pair_hit a own inj zero nz
    have n : y ≠ x := fun e => Bool.noConfusion (u.symm.trans (e ▸ v))
    have r := (a.leading hx p).1
    have c := (a.leading hy q).2
    let t := (f y).r x / (f x).r x
    let g := adjust f x y t
    have eq : Value s g = Value s f := value_adjust hx hy n t
    refine ⟨t,own.adjust u v _,eq,?_,adjust_keep inj r c t⟩
    have ky : (g y).atPair x y = 0 := by
      simp [g,t,adjust,n,Atom.atPair,div_mul_cancel₀ _ r.1]
    have outside (z : L) (hz : z ∈ s) (nx : z ≠ x) : (g z).atPair x y = 0 := by
      by_cases ny : z = y
      · subst z; exact ky
      simp only [g,adjust,ite_eq_right nx,ite_eq_right ny]
      by_contra h
      exact (a.hit own inj hz h).elim (fun t => nx t.1) (fun t => ny t.1)
    have kx : (g x).atPair x y = 0 := by
      have h : Value s g x y = 0 := by rw [eq,zero]
      rw [Value,sum_eq_single_of_mem _ hx outside] at h
      exact h
    intro z hz
    by_cases e : z = x
    · subst z; exact kx
    · exact outside _ hz e
  · push Not at nz
    have e : adjust f x y 0 = f := by
      funext z
      unfold adjust
      split_ifs <;> subst_vars <;> simp
    exact ⟨0,by rw [e]; exact own,by rw [e],by rw [e]; exact nz,by intros; rw [e]⟩

def cost (key : L → ℤ) (p : L × L) := key p.1 + key p.2

theorem clear_down (inj : Function.Injective key) (own : Owns key side s f)
    (U : Finset (L × L)) (down : ∀ p ∈ U, ∀ q, cost key q < cost key p → q ∈ U)
    (zero : ∀ p ∈ U, Value s f p.1 p.2 = 0) :
    ∃ g, Owns key side s g ∧ Value s g = Value s f ∧
      ∀ p ∈ U, ∀ z ∈ s, (g z).atPair p.1 p.2 = 0 := by
  induction U using Finset.induction_on_max_value (cost key) with
  | empty => exact ⟨f,own,rfl,by simp⟩
  | insert p U n hi ih =>
    have below (q : L × L) (h : cost key q < cost key p) : q ∈ U :=
      (mem_insert.mp (down p (mem_insert_self ..) q h)).resolve_left
        (fun e => h.ne (congrArg _ e))
    have d : ∀ a ∈ U, ∀ q, cost key q < cost key a → q ∈ U :=
      fun a ha q h => below q (h.trans_le (hi a ha))
    obtain ⟨g,u,e,k⟩ := ih d (fun a h => zero a (mem_insert_of_mem h))
    have first : First key s g p.1 p.2 := fun i j l => k (i,j) (below _ l)
    obtain ⟨t,b,v,w,z⟩ := adjust_cancel first u inj
      (by rw [e]; exact zero _ (mem_insert_self ..))
    refine ⟨_,b,v.trans e,?_⟩
    rintro a h j hj
    rcases mem_insert.mp h with rfl|ha
    · exact w j hj
    · have ne : a ≠ p := fun e => n (e ▸ ha)
      rw [z _ _ (hi _ ha) ne]
      exact k _ ha _ hj

theorem clear [Fintype L] (inj : Function.Injective key) (own : Owns key side s f)
    (d : ℤ) (zero : ∀ i j, key i + key j < d → Value s f i j = 0) :
    ∃ g, Owns key side s g ∧ Value s g = Value s f ∧
      ∀ i j, key i + key j < d → ∀ z ∈ s, (g z).atPair i j = 0 := by
  let U := univ.filter (fun p => cost key p < d)
  obtain ⟨g,a,e,t⟩ := clear_down inj own U
    (fun _ h q l => mem_filter.mpr ⟨mem_univ _,l.trans (mem_filter.mp h).2⟩)
    (fun p hp => zero _ _ (mem_filter.mp hp).2)
  exact ⟨g,a,e,fun i j h => t (i,j) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

end NR15.Tier.Factorization
