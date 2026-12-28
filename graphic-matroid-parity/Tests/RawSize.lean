import Tests.RawScan
import Tests.RawUpper

/-!
# The exact surviving dimensions of the two-copy family

Each retained label has one edge in each of the two copies, so
the number of active vertices is even. The optimality certificate
already gives a forest of 2s-2 edges. At least 2s-1 active vertices
are necessary, and there are only 2s+1 vertices in all.
-/

namespace GMP.RawSize

open RawScan
open Reduction.ArrayCode (Pair)

variable {n m s : ℕ}

/-- Active vertices come in pairs separated by the common shift s. -/
private theorem doubled (G : Instance (Fin n) (Fin m))
    (mirror : ∀ p, (G.edge (p,false)).1.val < s ∧ (G.edge (p,false)).2.val < s ∧
      (G.edge (p,true)).1.val = s + (G.edge (p,false)).1.val ∧
      (G.edge (p,true)).2.val = s + (G.edge (p,false)).2.val) :
    ∃ t, G.active.card = 2*t := by
  let T (b : Bool) := G.retained.image (fun p => (G.edge (p,b)).1.val) ∪
    G.retained.image (fun p => (G.edge (p,b)).2.val)
  have mem (x : ℕ) (b : Bool) : x ∈ T b ↔ ∃ p ∈ G.retained,
      (G.edge (p,b)).1.val = x ∨ (G.edge (p,b)).2.val = x := by
    simp only [T,Finset.mem_union,Finset.mem_image]
    constructor
    · rintro (⟨p,hp,u⟩|⟨p,hp,u⟩)
      · exact ⟨p,hp,.inl u⟩
      exact ⟨p,hp,.inr u⟩
    rintro ⟨p,hp,u|u⟩
    · exact .inl ⟨p,hp,u⟩
    exact .inr ⟨p,hp,u⟩
  have split : G.active.image Fin.val = T false ∪ T true := by
    ext x
    rw [Finset.mem_image,Finset.mem_union,mem,mem]
    constructor
    · rintro ⟨v,ht,rfl⟩
      rcases Finset.mem_union.mp ht with l|r
      · obtain ⟨⟨p,b⟩,hp,rfl⟩ := Finset.mem_image.mp l
        cases b
        · exact .inl ⟨p,Instance.mem_positions.mp hp,.inl rfl⟩
        exact .inr ⟨p,Instance.mem_positions.mp hp,.inl rfl⟩
      obtain ⟨⟨p,b⟩,hp,rfl⟩ := Finset.mem_image.mp r
      cases b
      · exact .inl ⟨p,Instance.mem_positions.mp hp,.inr rfl⟩
      exact .inr ⟨p,Instance.mem_positions.mp hp,.inr rfl⟩
    rintro (⟨p,hp,u|u⟩|⟨p,hp,u|u⟩)
    · exact ⟨_,G.active_left hp false,u⟩
    · exact ⟨_,G.active_right hp false,u⟩
    · exact ⟨_,G.active_left hp true,u⟩
    exact ⟨_,G.active_right hp true,u⟩
  have copies : T true = (T false).image (s + ·) := by
    ext x
    rw [mem,Finset.mem_image]
    constructor
    · rintro ⟨p,hp,u|u⟩
      · exact ⟨_,(mem _ false).mpr ⟨p,hp,.inl rfl⟩,(mirror p).2.2.1.symm.trans u⟩
      exact ⟨_,(mem _ false).mpr ⟨p,hp,.inr rfl⟩,(mirror p).2.2.2.symm.trans u⟩
    rintro ⟨y,hy,rfl⟩
    obtain ⟨p,hp,u|u⟩ := (mem _ _).mp hy
    · exact ⟨p,hp,.inl ((mirror p).2.2.1.trans (congrArg (s + ·) u))⟩
    exact ⟨p,hp,.inr ((mirror p).2.2.2.trans (congrArg (s + ·) u))⟩
  have apart : Disjoint (T false) (T true) := by
    rw [copies,Finset.disjoint_left]
    intro x hx hy
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨p,_,u|u⟩ := (mem _ _).mp hx
    · have := (mirror p).1
      omega
    have := (mirror p).2.1
    omega
  refine ⟨(T false).card,?_⟩
  rw [← Finset.card_image_of_injective _ (Fin.val_injective (n := n)),split,
    Finset.card_union_of_disjoint apart,copies,Finset.card_image_of_injective _
      (show Function.Injective (s + ·) from fun _ _ e => Nat.add_left_cancel e),two_mul]

private theorem shape {a h : ℕ} {z : Pair} (fit : a + 2^h ≤ s) (mem : z ∈ tree s a h) :
    ∃ i j, i < s ∧ j < s ∧ z = both s i j := by
  induction h generalizing a with
  | zero => simp [tree] at mem
  | succ h ih =>
    rw [pow_succ] at fit
    simp only [tree,List.mem_append,List.mem_singleton] at mem
    rcases mem with (l|r)|rfl
    · exact ih (by omega) l
    · exact ih (by omega) r
    have : 0 < 2^h := by positivity
    exact ⟨_,_,by unfold last; omega,by unfold last; rw [pow_succ]; omega,rfl⟩

theorem dimensions (h r : ℕ) (hh : 0 < h) (hr : 0 < r) :
    let s := 2^h
    let G := graph (2*s) (trials s h r)
    G.active.card = 2*s ∧ G.retained.card = s-1 ∧
      RawUpper.limit G = 2*s-1 ∧ Nat.log 2 (RawUpper.limit G) = h := by
  let s := 2^h
  let L := trials s h r
  let G := graph (2*s) L
  have big : h < s := Nat.lt_two_pow_self
  have even : ∃ t, G.active.card = 2*t := by
    apply doubled (s := s)
    intro p
    have hp : label L p ∈ L := List.getElem_mem _
    have form : ∃ i j, i < s ∧ j < s ∧ label L p = both s i j := by
      rcases List.mem_append.mp hp with treeMem|rep
      · exact shape (by simp [s]) treeMem
      exact ⟨0,1,by omega,by omega,(List.mem_replicate.mp rep).2⟩
    obtain ⟨i,j,hi,hj,eq⟩ := form
    change (label L p).1.1 % (2*s+1) < s ∧ (label L p).1.2 % (2*s+1) < s ∧
      (label L p).2.1 % (2*s+1) = s + (label L p).1.1 % (2*s+1) ∧
      (label L p).2.2 % (2*s+1) = s + (label L p).1.2 % (2*s+1)
    simp only [eq,both,Nat.mod_eq_of_lt (by omega : i < 2*s+1),
      Nat.mod_eq_of_lt (by omega : j < 2*s+1), Nat.mod_eq_of_lt (by omega : s+i < 2*s+1),
      Nat.mod_eq_of_lt (by omega : s+j < 2*s+1)]
    exact ⟨hi,hj,trivial,trivial⟩
  obtain ⟨_,_,count,_,_,_,kept,upper,_,_,best⟩ := certificate h r hh hr
  change G.retained.card = s-1 at kept
  change G.active.card ≤ 2*s+1 at upper
  obtain ⟨K,forest,num⟩ := G.pack.cover best.1
  have card : K.card = s-1 := num.trans count
  have ne : (Instance.positions K).Nonempty := by
    apply Finset.card_pos.mp
    rw [Instance.card_positions]
    omega
  have lt := G.pack.reduced.card_lt_touched ne
    (G.pack.reduced.independent_of_forest forest)
  have cap : (G.pack.reduced.touched (Instance.positions K)).card ≤ G.active.card := by
    simpa using (G.pack.reduced.touched (Instance.positions K)).card_le_univ
  rw [Instance.card_positions] at lt
  obtain ⟨t,twice⟩ := even
  have eq : G.active.card = 2*s := by omega
  have limit : RawUpper.limit G = 2*s-1 := by
    unfold RawUpper.limit
    omega
  refine ⟨eq,kept,limit,?_⟩
  change Nat.log 2 (RawUpper.limit G) = h
  rw [limit]
  exact Nat.log_eq_of_pow_le_of_lt_pow (by change s ≤ _; omega)
    (by rw [pow_succ]; change 2*s-1 < s*2; omega)

#print axioms dimensions

end GMP.RawSize
