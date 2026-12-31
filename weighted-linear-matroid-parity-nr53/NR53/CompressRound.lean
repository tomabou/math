import NR53.CompressCount

/-! Geometry of a compression site. At most one ordinary row is
present, so all nonzero two-row minors inside the site are private. -/
set_option autoImplicit false
namespace NR53.Cleared
open Finset Locations

section
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p} {D : Prices r e}
  {B Z : Selection p} {w : Fin p → ℤ} {P : Selection r} {G : Locations r e v}
  {k : Fin v} {i : Fin p} {x y : Fin r}

theorem color (G : Locations r e v) (P : Selection r) :
    ∀ k ∈ pick G P, ∀ l ∈ pick G P, G.color k = G.color l := by
  intro k hk l hl
  exact (Sites.in_group _ _ _ |>.mp hk).1.trans (Sites.in_group _ _ _ |>.mp hl).1.symm

theorem shape (hk : k ∈ pick G P) :
    (G.star k).card ≤ 2 ∧ (piece G.site k (univ : Selection r)).card = (G.star k).card ∧
    (piece G.site k (univ : Selection r)).card ≤ (piece G.site k P).card+1 := by
  have t := (Sites.in_group _ _ _ |>.mp hk).2
  unfold Sites.eligible at t
  split at t <;> [assumption; omega]

theorem minor_diff (nz : minor2 A i x y ≠ 0) : x ≠ y := by
  rintro rfl
  simp [minor2,mul_comm] at nz

theorem only_two (hk : k ∈ pick G P) (a : G.site x = k) (b : G.site y = k)
    (nz : minor2 A i x y ≠ 0) :
    piece G.site k univ = {x,y} ∧ (G.star k).card = 2 := by
  have ne := minor_diff nz
  have sub : ({x,y} : Selection r) ⊆ piece G.site k univ := by
    intro j hj
    simp only [mem_insert,mem_singleton] at hj
    rcases hj with rfl|rfl <;> simp [a,b]
  have e : ({x,y} : Selection r).card = 2 := card_eq_two.mpr ⟨_,_,ne,rfl⟩
  obtain ⟨d,f,_⟩ := shape hk
  have le := card_le_card sub
  exact ⟨(eq_of_subset_of_card_le sub (by omega)).symm,by omega⟩

theorem private_id (h : Cleared A w D B P Z) (hk : k ∈ pick G P)
    (a : G.site x = k) (b : G.site y = k) (nz : minor2 A i x y ≠ 0) :
    i ∈ Z := by
  have t := h.one _ _ _ nz
  obtain ⟨pair,d⟩ := only_two hk a b nz
  have pos : (piece G.site k P).Nonempty := card_pos.mp (by
    obtain ⟨_,e,le⟩ := shape hk; omega)
  obtain ⟨z,hz⟩ := pos
  obtain ⟨p,q⟩ := mem_piece.mp hz
  have m : z ∈ ({x,y} : Selection r) := pair ▸ mem_piece.mpr ⟨mem_univ _,q⟩
  by_contra no
  simp only [ind,ite_eq_right no] at t
  simp only [mem_insert,mem_singleton] at m
  rcases m with rfl|rfl <;> rw [ite_eq_left p] at t <;> omega

def Limit (A : Mat F r p) (w : Fin p → ℤ) (G : Locations r e v)
    (D : Prices r e) (k : Fin v) (n : ℕ) : Prop :=
  (∃ i ∈ G.star k, D.len i = n) ∨
    ∃ i x y, G.site x = k ∧ G.site y = k ∧ minor2 A i x y ≠ 0 ∧
      D.price x + D.price y + 2*n = w i

theorem half (h : Cleared A w D B P Z) (g : G.Fits D)
    (co : Coherent D univ) (even : ∀ j ∈ Z, Even (w j)) (hk : k ∈ pick G P)
    (a : G.site x = k) (b : G.site y = k) (nz : minor2 A i x y ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ D.price x + D.price y + 2*n = w i := by
  have j := h.private_id hk a b nz
  have t := co x (mem_univ _) y (mem_univ _)
  rw [g.zero (a.trans b.symm),add_zero,even_iff_two_dvd] at t
  have u := even_iff_two_dvd.mp (even i j)
  have le := h.strict _ j _ _ nz (g.same x y (a.trans b.symm))
  exact ⟨(w i - (D.price x + D.price y)).toNat / 2,by omega,by omega⟩

end

/-! P.1.2. Simultaneous motion, bounded by either an incident length or
exactly half a slack. The lower bound stays unchanged on this round. -/
section
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p} {D : Prices r e}
  {B Z : Selection p} {w : Fin p → ℤ} {P : Selection r} {G : Locations r e v}
  {u : Fin v → ℕ} {k : Fin v}

structure Round (A : Mat F r p) (w : Fin p → ℤ) (G : Locations r e v)
    (D : Prices r e) (P : Selection r) (u : Fin v → ℕ) : Prop where
  active : ∀ k, 0 < u k ↔ k ∈ pick G P
  event : ∀ k ∈ pick G P, Limit A w G D k (u k)
  least : ∀ k d, Limit A w G D k d → u k ≤ d

theorem widths (h : Cleared A w D B P Z) (g : G.Fits D) (co : Coherent D univ)
    (even : ∀ j ∈ Z, Even (w j)) (degree : ∀ k, 0 < (G.star k).card) :
    ∃ u, Round A w G D P u := by
  classical
  have existsLimit (k) : ∃ d, Limit A w G D k d := by
    obtain ⟨i,hi⟩ := card_pos.mp (degree k)
    exact ⟨D.len i,Or.inl ⟨i,hi,rfl⟩⟩
  let u := fun k => if k ∈ pick G P then Nat.find (existsLimit k) else 0
  have event (k) (hk : k ∈ pick G P) : Limit A w G D k (u k) := by
    rw [show u k = Nat.find (existsLimit k) by simp [u,hk]]
    exact Nat.find_spec _
  refine ⟨u,?_,event,?_⟩
  · intro k
    constructor
    · intro pos
      unfold u at pos
      split at pos <;> [assumption; omega]
    · intro hk
      rcases event k hk with ⟨i,hi,eq⟩|⟨i,x,y,a,b,nz,t⟩
      · rw [← eq]; exact g.positive k _ hi
      · obtain ⟨n,pos,eq⟩ := h.half g co even hk a b nz
        omega
  · intro k d z
    unfold u
    split <;> [exact Nat.find_min' _ z; omega]

namespace Round
theorem legal (q : Round A w G D P u) (g : G.Fits D) : G.Legal D u :=
  g.legal (fun k l a b => color G P k ((q.active k).mp a) l ((q.active l).mp b))
    (fun k i hi => q.least k _ (Or.inl ⟨i,hi,rfl⟩))

theorem weak (q : Round A w G D P u) (h : Cleared A w D B P Z)
    (g : G.Fits D) (co : Coherent D univ) (even : ∀ j ∈ Z, Even (w j)) :
    Weak A w (G.move D u) := by
  refine ⟨fun i hi => h.weak.odd i (by simp only [move] at hi; omega),?_⟩
  intro i x y nz
  have le := h.weak.localBound _ _ _ nz
  change D.price x + u (G.site x) + (D.price y + u (G.site y)) +
    (G.move D u).dist x y ≤ _
  by_cases eq : G.site x = G.site y
  · rw [g.kept u eq,← eq]
    by_cases t : 0 < u (G.site x)
    · obtain ⟨n,_,s⟩ := h.half g co even ((q.active _).mp t) rfl eq.symm nz
      have := q.least _ n (Or.inr ⟨_,_,_,rfl,eq.symm,nz,s⟩)
      omega
    · rw [g.zero eq] at le
      omega
  · have lt := g.cross eq (q.legal g)
    omega

theorem lower (q : Round A w G D P u) (g : G.Fits D) :
    Weak.lower (G.move D u) = Weak.lower D := by
  have t := rise (q.legal g) univ
  have eq (k) : ((G.nodes univ).load k:ℤ)*u k = ((G.nodes univ).deg k:ℤ)*u k := by
    by_cases a : 0 < u k
    · exact congrArg (fun n : ℕ => (n:ℤ)*u k) (shape ((q.active k).mp a)).2.1
    · simp [Nat.eq_zero_of_not_pos a]
  simp only [eq,sub_self] at t
  unfold Weak.lower
  omega
end Round

end

/-! If two isolated co-located axes give a private equality, both
are eliminated by a full-rank selection in that block. The disjoint
incident sets then let us count all contractions simultaneously. -/
section
variable {F : Type} [Field F] {r p e v : ℕ} {A : Mat F r p} {D : Prices r e}
  {B Z : Selection p} {w : Fin p → ℤ} {P T : Selection r} {G : Locations r e v}
  {u : Fin v → ℕ} {k : Fin v}

def Swept (A : Mat F r p) (w : Fin p → ℤ) (D : Prices r e) (Z : Selection p)
    (T : Selection r) :=
  ∀ i ∈ Z, ∀ x y, minor2 A i x y ≠ 0 → D.same x y → D.price x + D.price y = w i →
    (∀ z, D.same x z → z = x ∨ z = y) → x ∉ T ∧ y ∉ T

theorem Round.omit_one (q : Round A w G D P u) (h : Cleared A w D B P Z)
    (g : G.Fits D) (paths : G.Paths D) (swept : Swept A w (G.move D u) Z T)
    (hk : k ∈ pick G P) :
    ∃ i j, G.Omit (G.move D u) T k i j := by
  by_cases hit : ∃ i ∈ G.star k, (G.move D u).len i = 0
  · obtain ⟨i,hi,z⟩ := hit
    exact ⟨i,i,hi,hi,Or.inl z⟩
  have keep (i) (hi : i ∈ G.star k) : (G.move D u).len i ≠ 0 :=
    fun z => hit ⟨i,hi,z⟩
  have no : ¬ ∃ i ∈ G.star k, D.len i = u k := by
    rintro ⟨i,hi,t⟩
    have le := G.toll_le u k i
    rw [toll,ite_eq_left hi] at le
    exact keep i hi (Nat.sub_eq_zero_of_le (t.le.trans le))
  obtain ⟨i,x,y,hx,hy,nz,eq⟩ := (q.event _ hk).resolve_left no
  obtain ⟨pair,d⟩ := only_two hk hx hy nz
  have same : (G.move D u).same x y := by
    intro j hj
    exact g.same _ _ (hx.trans hy.symm) j (by dsimp only [move] at hj; omega)
  have val : (G.move D u).price x + (G.move D u).price y = w i := by
    simp only [move,hx,hy]; omega
  have two (z) (a : G.site z = k) : z = x ∨ z = y := by
    have m : z ∈ piece G.site k univ := mem_piece.mpr ⟨mem_univ _,a⟩
    simpa [pair] using m
  have alone (z) (s : (G.move D u).same x z) : z = x ∨ z = y := by
    apply two
    by_contra ne
    obtain ⟨j,hj,diff⟩ := g.separate x z (by rw [hx]; exact Ne.symm ne)
    exact diff (s j (keep j (hx ▸ hj)))
  have del := swept i (h.private_id hk hx hy nz) x y nz same val alone
  have skip (z) (hz : z ∈ T) : G.site z ≠ k := by
    intro a
    rcases two z a with e|e
    · exact del.1 (e ▸ hz)
    · exact del.2 (e ▸ hz)
  obtain ⟨a,b,ne,t⟩ := card_eq_two.mp d
  have ha : a ∈ G.star k := by simp [t]
  have hb : b ∈ G.star k := by simp [t]
  exact ⟨a,b,ha,hb,Or.inr ⟨ne,Nat.pos_of_ne_zero (keep b hb),
    fun z hz l hl => paths.parallel ne t (skip z hz) (skip l hl)⟩⟩

theorem Round.shrink (q : Round A w G D P u) (h : Cleared A w D B P Z)
    (g : G.Fits D) (paths : G.Paths D) (swept : Swept A w (G.move D u) Z T)
    (many : D.live.card+1 ≤ 64*(pick G P).card) :
    ∃ f, (G.move D u).Respects T f ∧
      64*(((G.move D u).fold f).live.card+1) ≤ 63*(D.live.card+1) := by
  obtain ⟨f,a,t⟩ := prune_group g (color G P) (moved_live G D u)
    (fun _ hk => q.omit_one h g paths swept hk)
  exact ⟨f,a,by omega⟩

end

end NR53.Cleared
