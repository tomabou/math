import GMP.Tour.Exchange
import GMP.Tour.Compose
import GMP.Tour.Ordered

/-!
# From token names to the ranks of the next tour

For each changed edge the input supplies its two endpoint token names.
The rank queries for these names may come from any earlier version
directory. The proof also specifies exactly where a cut was introduced.
-/

namespace GMP.Tour

open GMP.Cost

structure Changes (L marker : ℕ) (prev post : ℕ → ℕ) (tokens : Points) : Prop where
  tour : Cycle L post
  fit : ∀ i < 2*tokens.size, leg tokens i < L ∧ leg tokens i ≠ marker
  unique : ∀ i < 2*tokens.size, ∀ j < 2*tokens.size, leg tokens i = leg tokens j → i = j
  link : ∀ i < 2*tokens.size, post (leg tokens i) = prev (leg tokens (twin i))
  fixed : ∀ t < L, ¬ altered tokens t → post t = prev t

structure Located (rank : ℕ → ℕ) (tokens positions : Points) : Prop where
  size : positions.size = tokens.size
  value : ∀ i < tokens.size, point positions false i =
    (rank (point tokens false i).1,rank (point tokens false i).2)

def Maps (L : ℕ) (r s : ℕ → ℕ) (a : Atlas) :=
  ∃ f g, Movement L f g a ∧ ∀ t < L, s t = f (r t)

variable {L marker i bits : ℕ} {prev post rank g rho r s t : ℕ → ℕ}
    {tokens positions : Points} {a b : Atlas}

theorem Located.leg_eq (h : Located rank tokens positions) (hi : i < 2*tokens.size) :
    leg positions i = rank (leg tokens i) := by
  rw [leg,leg,h.value (i/2) (by omega)]
  split <;> rfl

theorem Changes.marker_fixed (h : Changes L marker prev post tokens) (lt : marker < L) :
    post marker = prev marker := by
  apply h.fixed _ lt
  rintro ⟨i,hi,eq⟩
  exact (h.fit _ hi).2 eq

theorem Changes.swaps (h : Changes L marker prev post tokens)
    (old : Ordered L marker prev rank) (p : Perm L rank g)
    (same : ∀ t < L, rho (rank t) = rank (post t))
    (pos : Located rank tokens positions) : Swaps L rho positions := by
  have lt (i : ℕ) (hi : i < 2*positions.size) : i < 2*tokens.size := by rwa [pos.size] at hi
  refine ⟨h.tour.transfer p same,?_,?_,?_,?_,?_⟩
  · rw [show L-1 = rank marker by have := old.last; omega,same _ old.mark,
      h.marker_fixed old.mark,old.first]
  · intro i hi
    obtain ⟨bound,ne⟩ := h.fit _ (lt i hi)
    have small := old.bound bound
    have last := old.last
    have nz := mt (old.inj _ bound _ old.mark) ne
    rw [pos.leg_eq (lt i hi)]
    omega
  · intro i hi j hj eq
    rw [pos.leg_eq (lt i hi),pos.leg_eq (lt j hj)] at eq
    exact h.unique i (lt i hi) j (lt j hj) (old.inj _ (h.fit _ (lt i hi)).1 _
      (h.fit _ (lt j hj)).1 eq)
  · intro i hi
    have bound := lt i hi
    have other := h.fit _ (twin_bound bound)
    rw [pos.leg_eq bound,same _ (h.fit _ bound).1,h.link _ bound,
      old.step other.1 other.2,pos.leg_eq (twin_bound bound)]
  intro x hx miss
  have xlt : x < L := by omega
  have mt : g x ≠ marker := by
    intro eq
    have same := p.right _ xlt
    rw [eq] at same
    have := old.last
    omega
  have no : ¬ altered tokens (g x) := by
    rintro ⟨i,hi,eq⟩
    exact miss ⟨i,by rwa [pos.size],by rw [pos.leg_eq hi,eq,p.right _ xlt]⟩
  have back := same _ (p.backward _ xlt)
  rwa [p.right _ xlt,h.fixed _ (p.backward _ xlt) no,old.step (p.backward _ xlt) mt,
    p.right _ xlt] at back

theorem Changes.exchange (h : Changes L marker prev post tokens)
    (old : Ordered L marker prev rank) (pos : Located rank tokens positions)
    (small : L ≤ 2^bits) :
    let z := Tour.exchange positions L bits
    let k := 2*tokens.size+1
    (∃ fresh, Ordered L marker post fresh ∧ Maps L rank fresh z.1) ∧
    z.1.1.size = k ∧
    (∀ x, Mark z.1.1 x ↔ x = 0 ∨ ∃ y, altered positions y ∧ x = y+1) ∧
    z.2 ≤ 46+139*k+bits*(126+144*k) := by
  obtain ⟨g,ord⟩ := old.order
  let rho := rank ∘ post ∘ g
  have same (x : ℕ) (hx : x < L) : rho (rank x) = rank (post x) := by
    simp [rho,ord.perm.left _ hx]
  have w := h.swaps old ord.perm same pos
  obtain ⟨u,new⟩ := w.tour.ranks w.tour.pos
  have result := exchange_spec w new small
  have ordered := old.translate ord.perm h.tour (h.marker_fixed old.mark) same new
  refine ⟨⟨_,ordered,_,_,result.1,fun _ _ => rfl⟩,?_,result.2.2.1,?_⟩
  · rw [← pos.size]
    exact result.2.1
  rw [← pos.size]
  exact result.2.2.2

theorem Maps.compose (h : Maps L r s a) (k : Maps L s t b) (sa : a.1.size ≤ 2^bits)
    (sb : b.1.size ≤ 2^bits) (small : L ≤ 2^bits) :
    let z := Tour.compose a b L bits
    let n := a.1.size+b.1.size
    Maps L r t z.1 ∧ z.1.1.size = n ∧ z.2 ≤ 34+91*n+bits*(84+96*n) := by
  obtain ⟨f,g,first,fr⟩ := h
  obtain ⟨u,v,second,su⟩ := k
  have spec := compose_spec first second sa sb small
  exact ⟨⟨_,_,spec.1,fun x hx => by rw [su _ hx,fr _ hx]; rfl⟩,spec.2.1,spec.2.2.2⟩

end GMP.Tour
