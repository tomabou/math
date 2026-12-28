import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card

/-!
# Sparsity after consecutive intervals of the tour are identified

The two occurrences of every tree edge give a chord. After partitioning
the linear tour, the two interval numbers give an ordered pair. Three
times the number of intervals suffices even when many chords share
one interval and a chord may have both endpoints in it.

A long chord is charged to a strictly internal index that no strictly
smaller chord inside it straddles. This is an injective charge.
-/

namespace GMP.Tour

abbrev Chord := ℕ × ℕ

def Crossing (x y : Chord) := x.1 < y.1 ∧ y.1 < x.2 ∧ x.2 < y.2

def Nested (s : Finset Chord) := ∀ x ∈ s, ∀ y ∈ s, ¬ Crossing x y

def Within (y x : Chord) := x.1 ≤ y.1 ∧ y.2 ≤ x.2

def Separates (c : ℕ) (x : Chord) := x.1 < c ∧ c < x.2

def Private (s : Finset Chord) (x : Chord) (c : ℕ) :=
  Separates c x ∧ ∀ y ∈ s, Within y x → Separates c y → y = x

variable {H c : ℕ} {s : Finset Chord} {x y : Chord}

theorem Nested.charge (h : Nested s) (long : x.1 + 1 < x.2) :
    ∃ c, Private s x c := by
  let K := insert (x.1+1) ((Finset.range x.2).filter fun q => (x.1,q) ∈ s)
  let big := K.max' (Finset.insert_nonempty _ _)
  have mem : big ∈ K := Finset.max'_mem _ _
  have max : ∀ t ∈ K, t ≤ big := fun t ht => Finset.le_max' K t ht
  have left : x.1 < big := max (x.1+1) (Finset.mem_insert_self _ _)
  have or : big = x.1+1 ∨ big < x.2 ∧ (x.1,big) ∈ s := by
    simpa [K,Finset.mem_filter,Finset.mem_range] using mem
  have right : big < x.2 := or.elim (fun e => e.symm ▸ long) And.left
  refine ⟨big,⟨left,right⟩,?_⟩
  intro y hy incl sep
  obtain ⟨l,r⟩ := incl
  obtain ⟨a,b⟩ := sep
  have e : y.1 = x.1 := by
    by_contra neq
    rcases or with eq|k
    · omega
    · exact h _ k.2 _ hy ⟨lt_of_le_of_ne l (Ne.symm neq),a,b⟩
  have d : y.2 = x.2 := by
    by_contra neq
    have t := max y.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_of_le_of_ne r neq),by rwa [← e,Prod.mk.eta]⟩))
    omega
  exact Prod.ext e d

theorem Nested.comparable (h : Nested s) (hx : x ∈ s) (hy : y ∈ s)
    (a : Separates c x) (b : Separates c y) : Within x y ∨ Within y x := by
  have e := h x hx y hy
  have f := h y hy x hx
  unfold Crossing Within Separates at *
  omega

theorem Nested.private_unique (h : Nested s) (hx : x ∈ s) (hy : y ∈ s)
    (a : Private s x c) (b : Private s y c) : x = y :=
  (h.comparable hx hy a.1 b.1).elim (fun k => b.2 _ hx k a.1)
    (fun k => (a.2 _ hy k b.1).symm)

theorem Nested.card (h : Nested s) (bound : ∀ x ∈ s, x.1 ≤ x.2 ∧ x.2 < H) :
    s.card ≤ 3*H := by
  have choose (x : Chord) : ∃ c, x.1+1 < x.2 → Private s x c := by
    by_cases e : x.1+1 < x.2
    · obtain ⟨c,k⟩ := h.charge e
      exact ⟨c,fun _ => k⟩
    · exact ⟨0,fun d => (e d).elim⟩
  let cut := fun z => Classical.choose (choose z)
  have ok (x : Chord) (l : x.1+1 < x.2) : Private s x (cut x) :=
    Classical.choose_spec (choose x) l
  let key := fun z : Chord => if z.1 = z.2 then z.1 else
    if z.1+1 = z.2 then H+z.1 else 2*H+cut z
  have small (x : Chord) (hx : x ∈ s) (d : x.1+1 < x.2) : cut x < H :=
    (ok _ d).1.2.trans (bound _ hx).2
  rw [← Finset.card_range (3*H)]
  apply Finset.card_le_card_of_injOn key
  · intro z hz
    have a := bound _ hz
    rw [Finset.mem_coe,Finset.mem_range]
    unfold key
    split_ifs <;> first | omega | have := small z hz (by omega); omega
  · intro u hu v hv he
    have a := bound _ hu
    have b := bound _ hv
    have au : u.1+1 < u.2 → cut u < H := small u hu
    have bv : v.1+1 < v.2 → cut v < H := small v hv
    unfold key at he
    split_ifs at he <;> first | exact Prod.ext (by omega) (by omega) | skip
    have eq : cut u = cut v := by omega
    exact h.private_unique hu hv (ok u (by omega)) (eq.symm ▸ ok v (by omega))

def image (f : ℕ → ℕ) (x : Chord) : Chord := (f x.1,f x.2)

theorem Nested.partition (h : Nested s) (f : ℕ → ℕ) (mono : Monotone f)
    (bound : ∀ x ∈ s, x.1 ≤ x.2 ∧ f x.2 < H) :
    (s.image (image f)).card ≤ 3*H := by
  have inv {a b} (e : f a < f b) : a < b := lt_of_not_ge (fun k => e.not_ge (mono k))
  apply Nested.card
  · intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    exact fun e => h _ hx _ hy ⟨inv e.1,inv e.2.1,inv e.2.2⟩
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  exact ⟨mono (bound x hx).1,(bound x hx).2⟩

end GMP.Tour
