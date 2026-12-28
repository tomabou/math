import GMP.Cluster.Rake.Merge

/-!
# Boundary certificates for a contraction

A cluster carries its upper and lower boundary vertices, with zero
for absence. At compression every edge at the intermediate vertex
is captured. At a rake the other child gives an outside incidence
at that vertex. Every other boundary survives the merger.
-/

namespace GMP.Cluster.Rake

def contact (f : Shape) (e z : ℕ) :=
  z = e+1 ∨ z = (f (e+1)).parent

def frontier (N : ℕ) (f : Shape) (S : Set ℕ) (z : ℕ) :=
  (∃ e, Valid N e ∧ contact f e z ∧ e ∈ S) ∧
  (∃ e, Valid N e ∧ contact f e z ∧ e ∉ S)

structure Band where
  top : ℕ
  low : ℕ
  region : Set ℕ

namespace Band

def Witness (s : Band) (z : ℕ) := z = s.top ∨ z = s.low

def Ordered (s : Band) :=
  s.top ≠ 0 → s.low ≠ 0 → s.top < s.low

def join (s t : Band) (rake : Bool) : Band :=
  ⟨s.top,if rake then s.low else t.low,s.region ∪ t.region⟩

structure Exact (N : ℕ) (f : Shape) (s : Band) : Prop where
  sorted : s.Ordered
  equal : ∀ z, z ≠ 0 → (s.Witness z ↔ Valid (N+1) z ∧ frontier N f s.region z)

variable {N z : ℕ} {f : Shape} {s t : Band} {rake : Bool} {S T : Set ℕ}

theorem old_border (h : frontier N f (S ∪ T) z) :
    frontier N f S z ∨ frontier N f T z := by
  obtain ⟨⟨e,he,a,mem⟩,⟨d,hd,b,out⟩⟩ := h
  rcases mem with left|right
  · exact .inl ⟨⟨e,he,a,left⟩,⟨d,hd,b,fun hit => out (.inl hit)⟩⟩
  exact .inr ⟨⟨e,he,a,right⟩,⟨d,hd,b,fun hit => out (.inr hit)⟩⟩

theorem remains (h : frontier N f S z) (sep : Disjoint S T) (miss : ¬ frontier N f T z) :
    frontier N f (S ∪ T) z := by
  classical
  obtain ⟨⟨e,he,a,inside⟩,⟨d,hd,b,out⟩⟩ := h
  have no : d ∉ T := fun yes =>
    miss ⟨⟨d,hd,b,yes⟩,⟨e,he,a,Set.disjoint_left.mp sep inside⟩⟩
  exact ⟨⟨e,he,a,.inl inside⟩,⟨d,hd,b,by rintro (x|x); exact out x; exact no x⟩⟩

theorem Exact.together (a : Exact N f s) (b : Exact N f t)
    (link : s.low = t.top) (live : s.low ≠ 0) (hz : z ≠ 0)
    (inS : s.Witness z) (inT : t.Witness z) : z = s.low := by
  rcases inS with l|l
  · have up := a.sorted (l ▸ hz) live
    rcases inT with r|r
    · omega
    have down := b.sorted (link ▸ live) (r ▸ hz)
    omega
  exact l

theorem Exact.merge (a : Exact N f s) (b : Exact N f t)
    (link : s.low = t.top) (live : s.low ≠ 0)
    (sep : Disjoint s.region t.region) (leaf : rake = true → t.low = 0)
    (middle : frontier N f (s.region ∪ t.region) s.low ↔ rake = true) :
    Exact N f (s.join t rake) := by
  have up := a.sorted
  have down := b.sorted
  have top : t.top ≠ 0 := link ▸ live
  constructor
  · intro nonzero low
    simp only [join] at nonzero low ⊢
    by_cases yes : rake = true
    · rw [ite_eq_left yes]; exact up nonzero live
    rw [ite_eq_right yes] at low ⊢
    exact (up nonzero live).trans (link.trans_lt (down top low))
  intro z hz
  simp only [Witness,join]
  constructor
  · rintro (upper|lower)
    · have mem : s.Witness z := .inl upper
      obtain ⟨fit,yes⟩ := (a.equal _ hz).mp mem
      have no : ¬ frontier N f t.region z := by
        intro other
        have same := a.together b link live hz mem ((b.equal _ hz).mpr ⟨fit,other⟩)
        exact (a.sorted (upper ▸ hz) live).ne (upper.symm.trans same)
      exact ⟨fit,remains yes sep no⟩
    split at lower
    · next hit =>
        subst z
        exact ⟨((a.equal _ live).mp (.inr rfl)).1,middle.mpr hit⟩
    have mem : t.Witness z := .inr lower
    obtain ⟨fit,yes⟩ := (b.equal _ hz).mp mem
    have no : ¬ frontier N f s.region z := by
      intro other
      have same := a.together b link live hz ((a.equal _ hz).mpr ⟨fit,other⟩) mem
      exact (b.sorted top (lower ▸ hz)).ne (link.symm.trans (same.symm.trans lower))
    rw [Set.union_comm]
    exact ⟨fit,remains yes sep.symm no⟩
  rintro ⟨fit,hit⟩
  by_cases shared : z = s.low
  · subst z
    exact .inr (ite_eq_left (middle.mp hit)).symm
  rcases old_border hit with left|right
  · exact .inl (((a.equal _ hz).mpr ⟨fit,left⟩).resolve_right shared)
  have ne : z ≠ t.top := by omega
  have low := ((b.equal _ hz).mpr ⟨fit,right⟩).resolve_left ne
  have notRake : ¬ rake = true := fun yes => hz (low.trans (leaf yes))
  exact .inr (low.trans (ite_eq_right notRake).symm)

end Band
end GMP.Cluster.Rake
