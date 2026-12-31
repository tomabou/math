import NR53.AlarmDelay

/-! Exact tie semantics on the rectangular array. The result contains all first equalities, including zero cells but excluding persistent equalities. One coordinate pair has at most its two orientations. -/
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace NR53.Alarm
open Finset
variable {F X : Type} [Field F] [DecidableEq F] {I : Type*} {T : I → ℝ}
  {n m k p i j r s t w c l d : ℕ}
variable {h : ℕ} {b b' : Bool}
variable {u : Plan} {z : Banks} {P : Clocks} {K : Keys} {x y : Addr}
variable {D D' : ℤ} {r₀ : Addr → Bool}
variable {f : Result} {a₀ : Record} {L : Keys}
variable {Q V : Bool → ℕ → ℤ} {B : Grid F}

def Touch (u : Plan) (Q V : Axis) (d j i : ℕ) :=
  j < rows u ∧ i < cols u ∧ 0 < Q true j + Q false i ∧
  V true j + V false i < 0 ∧ flow Q V d true j + flow Q V d false i = 0

theorem Found.tagged (v : Found u P K z r₀ D f k)
    (s₀ : Synced u P K t Q V) (c : f.1 = 2*(d:ℤ)) (p : 0 < d) :
    listed f.2.2 x ↔ legal u x ∧ approach V x ∧ 0 < slackAt Q x ∧
      slackAt (flow Q V d) x = 0 := by
  rw [v.ties,At,c]
  constructor
  · rintro ⟨a,g⟩
    have q := s₀.positive_iff.mp ⟨a,g.symm ▸ (by positivity : (0:ℤ) < 2*d)⟩
    refine ⟨q.1,q.2.1,q.2.2,(frozen_iff (s₀.rates.pair q.1).2 q.2.1).mpr ?_⟩
    exact g.symm.trans (s₀.decode_key a).2.2
  · rintro ⟨l,g,m,j⟩
    have a := s₀.encode_key l g m
    exact ⟨a,(s₀.decode_key a).2.2.trans ((frozen_iff (s₀.rates.pair l).2 g).mp j).symm⟩

theorem Found.contact (v : Found u P K z r₀ D f k)
    (s₀ : Synced u P K t Q V) (c : f.1 = 2*(d:ℤ)) (p : 0 < d) :
    (∃ b, listed f.2.2 (directed b j i)) ↔ Touch u Q V d j i := by
  constructor
  · rintro ⟨b,e⟩
    obtain ⟨l,a,g,r⟩ := (v.tagged s₀ c p).mp e
    have z := s₀.rates.approaching l a
    rw [legal_directed] at l
    rw [slackAt_eq,row_directed,col_directed] at g r
    rw [row_directed,col_directed] at z
    exact ⟨l.1,l.2,g,z,r⟩
  · rintro ⟨l,a,g,m,r⟩
    obtain ⟨b,q⟩ := s₀.rates.orient l a m
    refine ⟨b,(v.tagged s₀ c p).mpr ⟨legal_directed.mpr ⟨l,a⟩,q,?_,?_⟩⟩
    · rw [slackAt_eq,row_directed,col_directed];exact g
    · rw [slackAt_eq,row_directed,col_directed];exact r

theorem directed_of (x : Addr) : directed x.1 (row x) (col x) = x := by
  rcases x with ⟨b,j,i⟩
  cases b <;> rfl

theorem distinct.address (s₀ : distinct a₀) (l : j < a₀.1) (r : i < a₀.1)
    (t : (a₀.2 j).1 = (a₀.2 i).1) (a : row (a₀.2 j) = row (a₀.2 i))
    (b : col (a₀.2 j) = col (a₀.2 i)) : j = i := by
  apply s₀ _ l _ r
  exact (directed_of _).symm.trans (by rw [t,a,b,directed_of])

end NR53.Alarm
