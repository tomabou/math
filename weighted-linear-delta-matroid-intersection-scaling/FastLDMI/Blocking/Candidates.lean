import FastLDMI.Blocking.Peel

/-!
Every linear test on the possible shell outputs can be decided on
the candidates produced by the low scan and the successive graphs.
Each detected candidate carries a real set of records with the
claimed cardinality and signed cofactor direction.
-/

namespace FastLDMI.Blocking.Records
open LDMI Pf Finset
noncomputable section

variable {U V K : Type} [Field K] [DecidableEq U] [Fintype U]
    {R : Records U K} {P Q : Finset U} {o u x y i j : U} {t : ℤ}

def Reach (R : Records U K) (o u : U) := ∃ P, R.Trail o u P

def Adj (R : Records U K) (t : ℤ) (x y : U) := ∃ P, R.Gold t x y P

def Active (R : Records U K) (o x : U) := ∃ u, R.Reach o u ∧ Edge R.A u x

theorem Adj.reverse (h : R.Adj t x y) : R.Adj t y x :=
  h.imp fun _ k => k.reverse

theorem Adj.mem (h : R.Adj t x y) : x ∈ R.E ∧ R.g x = t := by
  obtain ⟨_,k⟩ := h
  exact ⟨k.group.sub k.left,k.xlevel⟩

omit [Fintype U] in
theorem reach_bottom (lo : 2 * R.g o ≤ R.D) (g : R.g u = R.g o) :
    R.Reach o u ↔ o = u := by
  constructor
  · rintro ⟨P,h⟩
    exact (h.level g.symm).1
  rintro rfl
  exact ⟨_,.start o lo⟩

omit [Fintype U] in
theorem reach_next (lo : 2 * R.g x ≤ R.D) (gt : R.g o < R.g x) :
    R.Reach o x ↔ x ∈ R.E ∧ R.Active o (R.m x) := by
  constructor
  · rintro ⟨P,h⟩
    obtain ⟨hx,u,Q,l,_,e,_⟩ := h.last gt
    exact ⟨hx,u,⟨_,l⟩,e⟩
  · rintro ⟨hx,u,⟨P,h⟩,e⟩
    have := R.record hx
    have := R.contact e
    exact ⟨_,h.append hx (by omega) lo e⟩

omit [Fintype U] in
theorem active_row (hx : x ∈ R.E) (hi : R.D+2 ≤ 2*R.g x) (mid : R.g x ≤ R.D-R.g o) :
    R.Active o x ↔ R.Reach o (R.m x) := by
  have z := R.record hx
  rw [reach_next (by omega) (by omega),R.paired.inv hx,and_iff_right (R.paired.mem hx)]

theorem adj_odd (hx : x ∈ R.E) (gx : R.g x = t) (eq : 2*t = R.D+1) :
    R.Adj t x y ↔ R.m x = y := by
  constructor
  · rintro ⟨P,h⟩; exact (h.odd eq).1
  rintro rfl
  exact ⟨_,gold_odd hx gx eq⟩

theorem adj_even (hx : x ∈ R.E) (hy : y ∈ R.E)
    (gx : R.g x = t) (gy : R.g y = t) (eq : 2*t = R.D+2) :
    R.Adj t x y ↔ Edge R.A (R.m x) (R.m y) := by
  constructor
  · rintro ⟨P,h⟩; exact (h.even eq).1
  intro e
  exact ⟨_,gold_even hx hy gx gy eq e⟩

theorem adj_next (hx : x ∈ R.E) (hy : y ∈ R.E)
    (gx : R.g x = t) (gy : R.g y = t) (gt : R.D+2 < 2*t) :
    R.Adj t x y ↔ ∃ i j, R.Adj (t-1) i j ∧ Root.minor R.A (R.m x) (R.m y) i j ≠ 0 := by
  constructor
  · rintro ⟨P,h⟩
    obtain ⟨i,j,Q,k,d,_⟩ := h.next gt
    exact ⟨i,j,⟨_,k⟩,d⟩
  rintro ⟨i,j,⟨Q,k⟩,d⟩
  exact ⟨_,gold_next hx hy gx gy gt k d⟩

def emit (R : Records U K) (rows : U → V → K) (o : U) (P : Finset U) :=
  mix rows (insert o P) (cof R.A (insert o P))

def turn (R : Records U K) (rows : U → V → K) (u x y : U) (i : V) :=
  R.A u x * rows y i - R.A u y * rows x i

def Candidate (R : Records U K) (rows : U → V → K) (o : U) (t : ℤ) (v : V → K) :=
  (∃ u, R.Reach o u ∧ R.g u = t ∧ v = rows u) ∨
  ∃ u x y, R.Reach o u ∧ R.g u = R.D-t ∧ R.Adj t x y ∧
    (Edge R.A u x ∨ Edge R.A u y) ∧ v = R.turn rows u x y

variable {rows : U → V → K} {v : V → K}

theorem Candidate.realized (h : R.Candidate rows o t v) :
    ∃ P, R.tailGroup o P ∧ (P.card:ℤ) = 2*(t-R.g o) ∧ Ray (R.emit rows o P) v := by
  rcases h with ⟨u,⟨P,l⟩,rfl,rfl⟩|⟨u,x,y,⟨P,l⟩,g,⟨Q,k⟩,edge,rfl⟩
  · have z : R.Direction o (R.g u) P (basis u) := Or.inl ⟨u,l,rfl,rfl⟩
    refine ⟨P,z.sound.1,z.count,?_⟩
    have r := z.sound.2.1.mix rows (insert o P)
    have hu : u ∈ insert o P := by
      apply ((cof_ne R.alt).mp ((z.sound.2.1.ne u).mpr (by simp [basis]))).1
    have eq : mix rows (insert o P) (basis u) = rows u := by funext i; simp [mix,basis,hu]
    rw [eq] at r
    exact r
  · have z : R.Direction o t (P ∪ Q) (bend R.A u x y) :=
      Or.inr ⟨u,x,y,P,Q,l,g,k,rfl,edge,rfl⟩
    refine ⟨_,z.sound.1,z.count,?_⟩
    have r := z.sound.2.1.mix rows (insert o (P ∪ Q))
    rw [mix_bend _ _ (by simp [k.left]) (by simp [k.right])] at r
    exact r

omit [Fintype U] in
theorem mix_basis (rows : U → V → K) (hu : u ∈ P) : mix rows P (basis u) = rows u := by
  funext i
  simp [mix,basis,hu]

theorem Direction.candidate {b : U → K} (z : R.Direction o t P b) :
    R.Candidate rows o t (mix rows (insert o P) b) := by
  have dir := z.sound.2.1
  rcases z with ⟨u,l,eq,rfl⟩|⟨u,x,y,S,T,l,g,k,rfl,edge,rfl⟩
  · have hu := ((cof_ne R.alt).mp ((dir.ne u).mpr (by simp [basis]))).1
    exact Or.inl ⟨u,⟨_,l⟩,eq,mix_basis _ hu⟩
  exact Or.inr ⟨u,x,y,⟨_,l⟩,g,⟨_,k⟩,edge,mix_bend _ _ (by simp [k.left]) (by simp [k.right])⟩

theorem candidates [Fintype V] (lo : 2 * R.g o ≤ R.D) (z : V → K) :
    (∃ P, R.tailGroup o P ∧ (P.card:ℤ) = 2*(t-R.g o) ∧ test z (R.emit rows o P) ≠ 0) ↔
      ∃ v, R.Candidate rows o t v ∧ test z v ≠ 0 := by
  constructor
  · rintro ⟨P,h,m,nz⟩
    have active : ∃ i, cof R.A (insert o P) i ≠ 0 := by
      by_contra! e
      exact nz (by simp [emit,mix,test,e])
    obtain ⟨i,hi⟩ := active
    have c := h.count hi
    have eq : R.g i = t := by omega
    obtain ⟨b,k⟩ := direction_of_cof lo h hi
    rw [eq] at k
    exact ⟨_,k.candidate,(Ray.test_iff (k.sound.2.1.mix rows _) z).mp nz⟩
  rintro ⟨v,h,nz⟩
  obtain ⟨P,k,m,d⟩ := h.realized
  exact ⟨P,k,m,(d.test_iff z).mpr nz⟩

end
end FastLDMI.Blocking.Records
