import GMP.Queries.Anchor.Limits
import GMP.Tour.Chords

/-!
# Linear bound for occupied names in the short regime

For two coordinates, interpret the address of an end as a chord.
Different channel-side seeds use disjoint intervals. Within each
interval the scalar map is monotone, so a crossing in the image
would have been a crossing in the tour.
-/

namespace GMP.Queries.Anchor

open GMP.Tour Keys.Index

variable {A : Type} {C L H K R : ℕ} {p : Directory}
  {x : Multiset (Entry A 1)} {r s : Entry A 1} {b e : Bool}

def decode (R i : ℕ) : Chord := (i/R, i/R/R*R+i%R)

theorem decode_injective (R : ℕ) : Function.Injective (decode R) := by
  intro i j g
  obtain ⟨a,h⟩ := Prod.mk.inj g
  change i/R = j/R at a
  change i/R/R*R+i%R = j/R/R*R+j%R at h
  rw [a] at h
  have m := Nat.add_left_cancel h
  calc
    i = i%R + R*(i/R) := (Nat.mod_add_div i R).symm
    _ = j%R + R*(j/R) := by rw [m,a]
    _ = j := Nat.mod_add_div j R

def chord (p : Directory) (L H K : ℕ) (r : Entry A 1) (b : Bool) : Chord :=
  let u := seed r.2.1.1 b*radix H K
  (u+digit p L H r.2.1.1 (side r b).1,u+digit p L H r.2.1.1 (side r b).2)

structure Laminar (x : Multiset (Entry A 1)) : Prop where
  order : ∀ r ∈ x, ∀ b, Nat.le (side r b).1 (side r b).2
  avoid : ∀ r ∈ x, ∀ s ∈ x, r.2.1.1 = s.2.1.1 →
    ∀ b, ¬ Crossing (side r b) (side s b)

theorem Sized.digits (a : Sized p C L H K x) (hr : r ∈ x) (b : Bool) :
    digit p L H r.2.1.1 (side r b).1 < radix H K ∧
    digit p L H r.2.1.1 (side r b).2 < radix H K :=
  ⟨(fits_iff.mp (a.fits _ hr b)).1 _ List.mem_cons_self,
    (fits_iff.mp (a.fits _ hr b)).2 _ List.mem_cons_self⟩

theorem Sized.decode (a : Sized p C L H K x) (hr : r ∈ x) (b : Bool) :
    Anchor.decode (radix H K) (address p L H K r b) = chord p L H K r b := by
  obtain ⟨u,v⟩ := a.digits hr b
  unfold Anchor.decode address chord
  simp only [offset,addr_read v,addr_read u]
  rw [Nat.add_comm (_*radix H K) (digit p L H r.2.1.1 (side r b).2),
      Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt v]

theorem Sized.span (a : Sized p C L H K x) (hr : r ∈ x) (b : Bool) :
    seed r.2.1.1 b * radix H K ≤ (chord p L H K r b).1 ∧
    (chord p L H K r b).2 < (seed r.2.1.1 b + 1) * radix H K :=
  ⟨Nat.le_add_right _ _,addr_limit (a.digits hr b).2 _⟩

theorem Sized.no_cross (a : Sized p C L H K x) (f : Ordered.Valid p.1)
    (g : Ordered.Valid p.2) (l : Laminar x) (hr : r ∈ x) (hs : s ∈ x) :
    ¬ Crossing (chord p L H K r b) (chord p L H K s e) := by
  rintro ⟨lt,mid,up⟩
  have eq : seed r.2.1.1 b = seed s.2.1.1 e := by
    have sr := a.span hr b
    have ss := a.span hs e
    rcases lt_trichotomy (seed r.2.1.1 b) (seed s.2.1.1 e) with left|same|right
    · have := Nat.mul_le_mul_right (radix H K) left
      exact (mid.not_ge (sr.2.le.trans (this.trans ss.1))).elim
    · exact same
    · have := Nat.mul_le_mul_right (radix H K) right
      exact ((lt.trans (mid.trans up)).not_ge (ss.2.le.trans (this.trans sr.1))).elim
  obtain ⟨c,rfl⟩ := seed_eq eq
  apply l.avoid r hr s hs c b
  simp only [chord,c,Nat.add_lt_add_iff_left] at lt mid up
  have inv {i j} (h : digit p L H s.2.1.1 i < digit p L H s.2.1.1 j) :
      i < j := lt_of_not_ge (fun z => h.not_ge (digit_mono f g _ _ _ z))
  exact ⟨inv lt,inv mid,inv up⟩

theorem Sized.linear (a : Sized p C L H K x) (f : Ordered.Valid p.1)
    (g : Ordered.Valid p.2) (l : Laminar x) :
    (ends (x.map (label p L H K))).card ≤ 3*(2*C*radix H K) := by
  let U := ends (x.map (label p L H K))
  let S := U.image (Anchor.decode (radix H K))
  have mem (q : Chord) (hq : q ∈ S) : ∃ r ∈ x, ∃ b, q = chord p L H K r b := by
    obtain ⟨i,m,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨r,h,b,rfl⟩ := labels.mp m
    exact ⟨_,h,b,a.decode h b⟩
  have nested : Nested S := by
    intro u hu v hv
    obtain ⟨r,hr,b,rfl⟩ := mem u hu
    obtain ⟨s,hs,e,rfl⟩ := mem v hv
    exact a.no_cross f g l hr hs
  rw [← Finset.card_image_of_injective U (decode_injective (radix H K))]
  apply nested.card
  intro q hq
  obtain ⟨r,h,b,rfl⟩ := mem q hq
  refine ⟨Nat.add_le_add_left (digit_mono f g L H r.2.1.1 (l.order r h b)) _,?_⟩
  exact (a.span h b).2.trans_le (Nat.mul_le_mul_right _ (seed_bound (a.channel r h) b))

end GMP.Queries.Anchor
