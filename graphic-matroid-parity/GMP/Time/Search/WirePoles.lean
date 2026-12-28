import GMP.Time.Search.WireCast

/-!
# Completeness and size of the power-of-two gate sheet
-/

namespace GMP.Search.Wire.Print

open GMP.Cluster hiding Shape
open GMP.Cost GMP.Queries.Digit GMP.Search.Geometry

open GMP.Search.Indexing
open Atlas
attribute [local irreducible] roll slice bisect tag
variable {a : Site} {K N H i j d z t : ℕ} {k : TypeId} {y : Pattern} {u v : Pin} {m : Canopy.Store}

theorem poles_legal (g : Given a N K H i m) (q : a.room i d)
    (w : a.row y) (h : t < 1024) (u : j < 5) (x : pulse a i j y t d ≠ skip) :
    ∃ v r, pulse a i j y t d = arrow v r ∧ Spans a i v r := by
  cases d with
  | zero =>
    rw [pulse,siteSide] at x ⊢
    split
    · exact (x (ite_eq_left (by assumption))).elim
    rename_i e
    have n := g.sibling q u
    exact ⟨_,_,rfl,.one q w h ⟨n.1,n.2,Ne.symm e⟩⟩
  | succ d =>
    rw [pulse,siteUpper] at x ⊢
    split_ifs
    · exact ⟨_,_,rfl,.low q w h⟩
    · exact ⟨_,_,rfl,.high q w h⟩
    exact (x (ite_eq_right (by assumption))).elim

theorem poles_spec (g : Given a N K H i m) :
    poles.Correct (request a m i) a.base a.height 16431 (Spans a i) := by
  refine ⟨g.positive,?_,?_,?_⟩
  · rintro d h ⟨y,t,j⟩ w
    change a.row y ∧ t < 1024 ∧ j < 5 at w
    by_cases v : a.room i d
    · exact (cast_spec g v w.2.2 y t).2
    change (cast _).2 ≤ _
    rw [cast_blank g h v]
    decide
  · rintro d h ⟨y,t,j⟩ w
    change a.row y ∧ t < 1024 ∧ j < 5 at w
    change (cast _).1 ≠ skip → ∃ u v, (cast _).1 = arrow u v ∧ _
    by_cases v : a.room i d
    · rw [(cast_spec g v w.2.2 y t).1]
      exact poles_legal g v w.1 w.2.1 w.2.2
    rw [cast_blank g h v]
    exact fun n => (n rfl).elim
  intro u v h
  cases h with
  | @one j y t q r w o =>
    obtain ⟨e,d,f⟩ := g.off q o
    refine ⟨0,q.1,(y,t,e),⟨r,w,d⟩,?_⟩
    change (cast _).1 = _
    rw [(cast_spec g q d y t).1,pulse,siteSide,f,ite_eq_right (show i ≠ j from Ne.symm o.side)]
    rfl
  | @low d y t q r w =>
    refine ⟨d+1,q.1,(y,t,0),⟨r,w,show 0 < 5 by decide⟩,?_⟩
    exact (cast_spec g q (show 0 < 5 by decide) y t).1
  | @high d y t q r w =>
    refine ⟨d+1,q.1,(y,t,1),⟨r,w,show 1 < 5 by decide⟩,?_⟩
    exact (cast_spec g q (show 1 < 5 by decide) y t).1

theorem poles_work : poles.ix.work = 88 := rfl

theorem poles_volume (b h : ℕ) : poles.volume b h = h*((b^4*2048)*(1024*5)) := by
  change h*((rowIndex.size b).1*(1024*5)) = _
  rw [rowIndex_size]

theorem poles_price (b h : ℕ) : poles.budget b h 16431 ≤ 180000000000*(h*b^4+1) := by
  unfold Sheet.budget
  rw [poles_work,poles_volume]
  rw [← Nat.mul_assoc h,← Nat.mul_assoc h]
  omega

end GMP.Search.Wire.Print

