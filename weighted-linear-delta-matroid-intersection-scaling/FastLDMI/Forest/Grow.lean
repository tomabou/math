import FastLDMI.Forest.Table

/-!
# A positive branch and the full family of exposed lines
-/
open Matrix Finset
open scoped Matrix symmDiff
namespace FastLDMI.Polar

theorem sum_grow {V : Type} [Fintype V] [DecidableEq V] (q : V → ℤ) (h : V) (l : ℤ) :
    ∑ j, grow q h l j = ∑ j, q j - shift V l := by
  have e := score_grow q h l ∅
  have t : (∅ : Finset V) ∆ {h} = {h} := by ext; simp [mem_symmDiff]
  simp only [t,score_eq,card_singleton,Nat.cast_one,cost,sum_empty,sub_self,mul_zero] at e
  omega

namespace Table
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {T : Table V K} {P R : Rep V K} {J : Finset V}
  {h : V} {l : ℤ} {r : V → K}

def rise (T : Table V K) (h : V) (l : ℤ) : Table V K :=
  {T with q := grow T.q h l}

theorem rise_cap (T : Table V K) (h : V) (l : ℤ) (J : Finset V) :
    (T.rise h l).cap J = T.cap J + shift V l := by
  simp only [cap,rise,sum_grow]; omega

theorem rise_exact (T : Table V K) (h : V) (l : ℤ) (J : Finset V) (P : Rep V K) :
    (T.rise h l).Exact J P ↔
    Layer (T.state J) (grow T.q h l) (T.cap J + shift V l) P := by
  rw [Exact,rise_cap]; rfl

theorem Ordinary.rise (u : T.Ordinary) (h : V) (p : 0 ≤ l) : (T.rise h l).Ordinary := by
  refine ⟨⟨u.iso,fun J j => ?_⟩,u.even⟩
  rw [rise_cap]
  exact (u.bound J j).grow (u.even j) _ p h

theorem Ordinary.down (u : T.Ordinary) (j : T.legal J)
    (p : 0 < l) (e : (T.rise h l).Exact J P) :
    ∃ R v, T.Exact J R ∧ Ray h v P ∧ ∀ r, Tests R h r ↔ Tests P h r := by
  rw [rise_exact] at e
  obtain ⟨D,x⟩ := e.plane.chart
  obtain ⟨y,z⟩ := (e.test _).mp x
  obtain ⟨k,i,d⟩ := (achieves_grow (u.bound J j) (u.even j) p y).mp z
  have a : Peak (T.state J) T.q D := ⟨y,by rw [k]; exact u.bound _ j⟩
  have b := a.layer (u.plane J)
  rw [k] at b
  obtain ⟨S,w,t⟩ := rises (u.plane _) b (u.even j) p ((b.test _).mpr ⟨y,k⟩) d
  refine ⟨_,_,b,t.same (w.unique e),fun r => ?_⟩
  rw [e.read (u.plane _) d y z,b.read (u.plane _) d y k,d.stem_grow _ _ (y.alt (u.plane _))]

theorem Ordinary.uptest (u : T.Ordinary) (j : T.legal J) (p : 0 < l) (e : T.Exact J R) :
    Tests R h r ↔ ∃ S, (T.rise h l).Exact J S ∧ Tests S h r := by
  simp only [rise_exact]
  exact edge_test (u.plane _) e (u.even j) p

theorem Ordinary.create (u : T.Ordinary) (p : 0 < l)
    (tests : ∀ r : V → K, r ≠ 0 → ∃ R, T.offers R ∧ Tests R h r) :
    (T.rise h l).Good h := by
  refine ⟨u.rise h p.le,⟨?_,?_,?_⟩⟩
  · rintro _ ⟨_,_,e⟩; exact e.plane
  · rintro _ ⟨_,j,e⟩
    obtain ⟨_,v,_,r,_⟩ := u.down j p e
    exact ⟨v,r⟩
  · intro r n
    obtain ⟨R,⟨J,j,e⟩,z⟩ := tests _ n
    obtain ⟨S,a,b⟩ := (u.uptest j p e).mp z
    exact ⟨_,⟨J,j,a⟩,b⟩

theorem Good.length (g : (T.rise h l).Good h) (u : T.Ordinary) (p : 0 < l)
    {m : ℤ} (k : 0 < m) : (T.rise h m).Good h := by
  apply u.create k
  intro r n
  obtain ⟨P,⟨J,j,e⟩,t⟩ := g.full.tests _ n
  obtain ⟨R,_,w,_,b⟩ := u.down j p e
  exact ⟨R,⟨J,j,w⟩,(b r).mpr t⟩

end Table
end FastLDMI.Polar
