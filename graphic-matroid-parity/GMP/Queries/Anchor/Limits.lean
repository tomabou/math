import GMP.Queries.Anchor.Rename

/-!
# Address ranges and recovery of the two ends

The numerical bound concerns occupied names as well as the temporary
addresses used in the sort. The following file obtains a stronger
bound on occupied names for noncrossing token pairs.
-/

namespace GMP.Queries.Anchor

open GMP.Cost Keys.Index

variable {A : Type} {d C M L H K c : ℕ} {r s : Entry A d}
  {x : Multiset (Entry A d)} {p : Directory} {b e : Bool}

def maxNames (d C H K : ℕ) := (2*C) * (radix H K)^(2^d)

structure Sized (p : Directory) (C L H K : ℕ) (x : Multiset (Entry A d)) : Prop where
  channel : ∀ r ∈ x, r.2.1.1 < C
  fits : ∀ r ∈ x, ∀ b, Fits (radix H K) (digit p L H r.2.1.1) d (side r b)

theorem side_mem {i : ℕ} (h : i ∈ tokens d (side r b)) :
    i ∈ tokens (d+1) r.2.2 := by
  cases b
  · exact List.mem_append.mpr (.inl h)
  · exact List.mem_append.mpr (.inr h)

theorem Listed.sized (l : Listed p.1 x L)
    (s : History p.2 L C K) (pos : 0 < H) (ok : Bounds M C L x) :
    Sized p C L H K x :=
  ⟨fun r m => (ok.2 r m).1,fun _ m _ _ h => l.digit_lt s pos ok m (side_mem h)⟩

theorem seed_bound (h : c < C) (b : Bool) : seed c b < 2*C := by
  unfold seed
  cases b <;> simp <;> omega

theorem seed_eq {l : ℕ} (h : seed c b = seed l e) : c = l ∧ b = e := by
  unfold seed at h
  cases b <;> cases e <;> simp at h ⊢ <;> omega

theorem terminal_label (p : Directory) (L H K : ℕ) (r : Entry A d) (b : Bool) :
    terminal (label p L H K r) b = address p L H K r b := by cases b <;> rfl

theorem labels {i : ℕ} :
    i ∈ ends (x.map (label p L H K)) ↔ ∃ r ∈ x, ∃ b, address p L H K r b = i := by
  rw [mem_ends]
  constructor
  · rintro ⟨u,m,b,rfl⟩
    obtain ⟨r,h,rfl⟩ := Multiset.mem_map.mp m
    exact ⟨r,h,b,(terminal_label _ _ _ _ r b).symm⟩
  · rintro ⟨r,h,b,rfl⟩
    exact ⟨_,Multiset.mem_map.mpr ⟨_,h,rfl⟩,b,terminal_label _ _ _ _ r b⟩

theorem Sized.range (a : Sized p C L H K x) :
    ends (x.map (label p L H K)) ⊆ Finset.range (maxNames d C H K) := by
  intro i hi
  obtain ⟨r,m,b,rfl⟩ := labels.mp hi
  exact Finset.mem_range.mpr ((a.fits r m b).bound (seed_bound (a.channel r m) b))

theorem Sized.card (a : Sized p C L H K x) :
    (ends (x.map (label p L H K))).card ≤ maxNames d C H K :=
  (Finset.card_le_card a.range).trans_eq (Finset.card_range _)

theorem Sized.identical (a : Sized p C L H K x) (hr : r ∈ x) (hs : s ∈ x)
    (eq : address p L H K r b = address p L H K s e) :
    r.2.1.1 = s.2.1.1 ∧ b = e ∧
    List.Forall₂ (fun i j => digit p L H r.2.1.1 i = digit p L H s.2.1.1 j)
      (tokens d (side r b)) (tokens d (side s e)) := by
  obtain ⟨w,f⟩ := recover (a.fits r hr b) (a.fits s hs e) eq
  exact ⟨(seed_eq w).1,(seed_eq w).2,f⟩

end GMP.Queries.Anchor
