import FastLDMI.Arms.Conormal

/-! # Attaching the terminal columns to an independent family -/
open Matrix Finset LDMI Sum
open scoped Matrix
namespace FastLDMI.Arms
open Polar

variable {T U V K : Type} [Fintype T] [Fintype U] [Fintype V] [DecidableEq V] [Field K]
    {P : Matrix U V K} {R : Rep V K} {s : Finset U} {f : T → V} {t : Finset T}

def attach (f : T → V) (P : Matrix U V K) : Matrix (T ⊕ U) V K :=
  Matrix.of (Sum.elim (fun i => Star.unitVec K (f i)) P)

def apart (P : Matrix U V K) (s : Finset U) (f : T → V) (t : Finset T) :=
  ∀ i ∈ s, ∀ k ∈ t, P i (f k) = 0

omit [Fintype V] [Fintype T] [DecidableEq V] in
theorem apart.zero (a : apart P s f t) {x : U → K} (m : Supp s x) {k : T} (n : k ∈ t) :
    (x ᵥ* P) (f k) = 0 := by
  rw [vecMul,dotProduct]
  apply sum_eq_zero
  intro i _
  by_cases b : i ∈ s
  · exact mul_eq_zero_of_right _ (a i b k n)
  exact mul_eq_zero_of_left (m i b) _

omit [Fintype T] [Fintype V] [Fintype U] [DecidableEq V] in
theorem tail_supp {x : T ⊕ U → K} (m : Supp (t.disjSum s) x) :
    Supp s (x ∘ inr) :=
  fun i n => m (inr i) (by simpa)

omit [Fintype V] in
theorem attach_apply (f : T → V) (P : Matrix U V K) (x : T ⊕ U → K) (v : V) :
    (x ᵥ* attach f P) v =
      ∑ i, x (inl i) * Star.unitVec K (f i) v + ((x ∘ inr) ᵥ* P) v := by
  rw [vecMul,dotProduct,Fintype.sum_sum_type]
  rfl

omit [Fintype V] in
theorem attach_hit (a : apart P s f t) (h : Function.Injective f)
    {x : T ⊕ U → K} (m : Supp (t.disjSum s) x) {k : T} (n : k ∈ t) :
    (x ᵥ* attach f P) (f k) = x (inl k) := by
  classical
  rw [attach_apply,a.zero (tail_supp m) n,add_zero,sum_eq_single k,Star.delta,if_pos rfl,mul_one]
  · intro i _ b; rw [Star.delta,if_neg (fun e => b (h e)),mul_zero]
  simp

omit [Fintype V] in
theorem attach_miss (P : Matrix U V K) {x : T ⊕ U → K}
    (m : Supp (t.disjSum s) x) {v : V} (n : v ∉ t.image f) :
    (x ᵥ* attach f P) v = ((x ∘ inr) ᵥ* P) v := by
  rw [attach_apply,sum_eq_zero,zero_add]
  intro i _
  by_cases b : i ∈ t
  · rw [Star.delta,if_neg (fun e => n (mem_image.mpr ⟨i,b,e⟩)),mul_zero]
  rw [m _ (by simpa),zero_mul]

theorem Conormal.addTerminals [DecidableEq T] (q : Conormal P s R)
    (a : apart P s f t) (h : Function.Injective f) :
    Conormal (attach f P) (t.disjSum s) (turn K (t.image f) * R) := by
  refine ⟨(turn_iso K _).map q.plane,?_,?_,?_⟩
  · intro x m e
    have z : x ∘ inr = 0 := by
      apply q.independent _ (tail_supp m)
      ext v
      by_cases n : v ∈ t.image f
      · obtain ⟨i,k,rfl⟩ := mem_image.mp n
        exact a.zero (tail_supp m) k
      rw [← attach_miss P m n,e]
    ext u
    rcases u with i|i
    · by_cases n : i ∈ t
      · rw [← attach_hit a h m n,e]; rfl
      exact m _ (by simpa)
    exact congrFun z i
  · rintro _ ⟨z,rfl⟩
    rw [←mulVec_mulVec,turn_mv]
    let u := R *ᵥ z
    obtain ⟨x,m,e⟩ := q.position u ⟨z,rfl⟩
    let b : T ⊕ U → K := Sum.elim (fun i => if i ∈ t then mom u (f i) else 0) x
    have supp : Supp (t.disjSum s) b := by
      rintro (i|i) n
      · simp at n; simp [b,n]
      exact m _ (by simpa using n)
    refine ⟨b,supp,?_⟩
    ext v
    by_cases n : v ∈ t.image f
    · obtain ⟨i,k,rfl⟩ := mem_image.mp n
      rw [attach_hit a h supp k]
      simp only [pos,Function.comp_apply,changeAt,if_pos n,b,Sum.elim_inl,if_pos k]
      rfl
    rw [attach_miss P supp n]
    simp only [pos,Function.comp_apply,changeAt,if_neg n]
    exact congrFun e v
  · rintro _ ⟨z,rfl⟩
    rw [←mulVec_mulVec,turn_mv]
    let u := R *ᵥ z
    have m : On R u := ⟨z,rfl⟩
    rintro (i|i) k
    · simp at k
      obtain ⟨x,hx,e⟩ := q.position u m
      have n := mem_image_of_mem f k
      change Star.unitVec K (f i) ⬝ᵥ _ = _
      rw [Star.unit_dot]
      simp only [mom,Function.comp_apply,changeAt,if_pos n]
      exact (congrFun e (f i)).trans (a.zero hx k)
    simp at k
    change P i ⬝ᵥ _ = _
    rw [← q.momentum u m i k,dotProduct,dotProduct]
    apply sum_congr rfl
    intro v _
    by_cases n : v ∈ t.image f
    · obtain ⟨j,w,rfl⟩ := mem_image.mp n
      rw [a i k j w,zero_mul,zero_mul]
    simp only [mom,Function.comp_apply,changeAt,if_neg n]
    rfl

end FastLDMI.Arms
