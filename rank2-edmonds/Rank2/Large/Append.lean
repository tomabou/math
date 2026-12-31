import Rank2.Large.Test
import Rank2.Large.Flush

/-! The number of cache materializations over a long execution is
charged by differences of floor quotients. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Large.Cache

open Matrix Run Code
variable {I J K : Type} [Field K] [DecidableEq K] [Fintype I] [Fintype J]
  {s b N t H c : ℕ} {g : Gauge K} {T : Data I J K s}

def bill (s N t a c : ℕ) := (c/s - a/s) * flushCost N t

theorem bill_join {a x : ℕ} (ha : a ≤ x) (hc : x ≤ c) (s N t : ℕ) :
    bill s N t a x + bill s N t x c = bill s N t a c := by
  have h₁ := Nat.div_le_div_right ha (c := s)
  have h₂ := Nat.div_le_div_right hc (c := s)
  unfold bill
  rw [← Nat.add_mul]
  congr 1
  omega

theorem bill_top {a : ℕ} (hc : c ≤ a) (s N t : ℕ) :
    bill s N t 0 c ≤ (a/s) * flushCost N t :=
  Nat.mul_le_mul_right _ ((Nat.sub_le ..).trans (Nat.div_le_div_right hc))

theorem bill_next (hs : 0 < s) (c N t : ℕ) :
    (c+1)%s = (if c%s+1 = s then 0 else c%s+1) ∧
    bill s N t c (c+1) = (if c%s+1 = s then flushCost N t else 0) := by
  have he : c+1 = c%s+1+s*(c/s) := by have := Nat.mod_add_div c s; omega
  have hm : (c+1)%s = (c%s+1)%s := by rw [he,Nat.add_mul_mod_self_left]
  have hd : (c+1)/s = (c%s+1)/s + c/s := by rw [he,Nat.add_mul_div_left _ _ hs]
  rw [hm,bill,hd,Nat.add_sub_cancel]
  by_cases h : c%s+1 = s
  · simp [h,Nat.div_self hs]
  · have hh : c%s+1 < s := by have := Nat.mod_lt c hs; omega
    simp [h,Nat.mod_eq_of_lt hh,Nat.div_eq_of_lt hh]

abbrev PairTape (I J : Type) (s : ℕ) :=
  Both (Tape I J s) (Both (Table I Scalar) (Table J Scalar))

def append (m : MM.Product I J (Fin s)) (c : ℕ) : Code (PairTape I J s) (Tape I J s) :=
  if hs : 0 < s then
    let p := store (I := I) (J := J) ⟨c%s,Nat.mod_lt c hs⟩
    .cond (.le (.number s) (.plus (.number (c%s)) (.number 1))) (.seq p (flush m)) p
  else .fst

theorem append_meets {m : MM.Product I J (Fin s)} (hm : MM.Valid m t H)
    (ht : T.Good g b (c%s)) (hn : 0 < N) (hb : 2 ≤ b)
    (hi : Fintype.card I ≤ N) (hj : Fintype.card J ≤ N) (hs : 0 < s) (hs' : s ≤ N)
    {u : I → K} {v : J → K} (hu : ∀ i, height g (u i) ≤ b)
    (hv : ∀ j, height g (v j) ≤ b)
    (hx : Small g b (T.total + vecMulVec u v)) :
    ∃ T' : Data I J K s, T'.total = T.total + vecMulVec u v ∧ T'.Good g b ((c+1)%s) ∧
      Meets ((append m c).run (height g) (T.tape,u,v)) T'.tape
        (10+bill s N t c (c+1)) (flushH N H b) := by
  obtain ⟨hc,he⟩ := bill_next hs c N t
  have hk := Nat.mod_lt c hs
  have ht' := ht.put hk hu hv
  have hx' := ht.total_put u v hk
  have hr := store_meets g T ⟨c%s,hk⟩ u v
  have hf : Tests (.le (.number s) (.plus (.number (c%s)) (.number 1)) :
      Code (PairTape I J s) Flag) (height g) (T.tape,u,v) (s ≤ c%s+1) 5 0 :=
    ⟨_,decide_eq_true_iff,⟨rfl,le_rfl,le_rfl⟩⟩
  simp only [append,hs,↓reduceDIte]
  by_cases h : c%s+1 = s
  · simp only [h,↓reduceIte] at hc he
    rw [← hx'] at hx
    rw [he,← hx']
    have hv := seq_meets hr (flush_meets hm ht' hn hi hj hs')
    exact ⟨_,Data.total_fresh _ _,Data.good_fresh hx hb _ _,
      (cond_meets (hf.yes h.ge) hv).weaken (by omega) (by omega)⟩
  · simp only [h,↓reduceIte] at hc he
    rw [he,hc]
    exact ⟨_,hx',ht',(cond_meets (hf.no (by omega)) hr).weaken (by omega) (Nat.zero_le _)⟩

end Rank2.Large.Cache
