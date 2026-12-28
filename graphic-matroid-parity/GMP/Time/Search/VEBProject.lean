import GMP.Time.Search.VEBDomain

/-!
# Two digits and the effect of one insertion on the lower digit sets
-/

namespace GMP.Search.VEB

open GMP.Cost GMP.Queries.Digit

variable {b i j x y : ℕ} {S : Set ℕ}

theorem hi_lt (hx : x < b*b) : x / b < b := by
  have hb : 0 < b := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hx
  exact (Nat.div_lt_iff_lt_mul hb).mpr hx

theorem digits (hb : 0 < b) (hj : j < b) : (b*i+j)/b = i ∧ (b*i+j)%b = j := by
  rw [Nat.add_comm,Nat.add_mul_div_left _ _ hb,Nat.div_eq_of_lt hj,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hj,Nat.zero_add]
  exact ⟨rfl,rfl⟩

theorem encode_lt (hi : i < b) (hj : j < b) : b*i+j < b*b := by
  have := Nat.mul_le_mul_left b hi
  rw [Nat.mul_succ] at this
  omega

theorem cross (hi : i < x / b) (hj : j < b) : b*i+j < x := by
  have := Nat.mul_le_mul_left b hi
  rw [Nat.mul_succ] at this
  have := Nat.div_add_mod x b
  omega

theorem containing (hb : 0 < b) (hx : x ∈ S) : x%b ∈ bucket b S (x/b) :=
  ⟨Nat.mod_lt _ hb,by rwa [Nat.div_add_mod]⟩

theorem bucket_insert_same (hb : 0 < b) (S : Set ℕ) (x : ℕ) :
    bucket b (insert x S) (x/b) = insert (x%b) (bucket b S (x/b)) := by
  ext j
  simp only [bucket,Set.mem_ofPred_eq,Set.mem_insert_iff]
  have : b*(x/b)+j = x ↔ j = x%b := by
    constructor
    · intro h; have := Nat.div_add_mod x b; omega
    rintro rfl; exact Nat.div_add_mod _ _
  rw [this]
  have := Nat.mod_lt x hb
  exact ⟨fun h => h.2.imp id (fun v => ⟨h.1,v⟩),fun h => h.elim
    (fun e => ⟨e ▸ this,.inl e⟩) (fun v => ⟨v.1,.inr v.2⟩)⟩

theorem bucket_insert_ne (hb : 0 < b) (S : Set ℕ) (ne : i ≠ x / b) :
    bucket b (insert x S) i = bucket b S i := by
  ext j
  simp only [bucket,Set.mem_ofPred_eq,Set.mem_insert_iff]
  exact ⟨fun h => ⟨h.1,h.2.resolve_left fun eq => ne ((digits (i:=i) hb h.1).1.symm.trans
    (congrArg (·/b) eq))⟩,fun h => ⟨h.1,.inr h.2⟩⟩

theorem summary_insert (hb : 0 < b) (S : Set ℕ) (x : ℕ) :
    summary b (insert x S) = insert (x/b) (summary b S) := by
  ext i
  simp only [summary,Set.mem_ofPred_eq,Set.mem_insert_iff]
  rcases eq_or_ne i (x/b) with rfl|ne
  · exact ⟨fun _ => .inl rfl,fun _ => ⟨_,containing hb (Set.mem_insert x S)⟩⟩
  rw [bucket_insert_ne hb S ne,or_iff_right ne]

theorem split_le (_hb : 0 < b) (le : y ≤ x) :
    y/b < x/b ∨ y/b = x/b ∧ y%b ≤ x%b := by
  rcases (Nat.div_le_div_right (c:=b) le).lt_or_eq with lt|eq
  · exact .inl lt
  have hy := Nat.div_add_mod y b
  have hx := Nat.div_add_mod x b
  rw [eq] at hy
  exact .inr ⟨eq,by omega⟩

end GMP.Search.VEB

