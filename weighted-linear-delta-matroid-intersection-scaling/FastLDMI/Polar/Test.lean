import FastLDMI.Polar.Single

/-!
# Tests of the primitive line

A test is injective on the intersection with the flat space precisely
when an appropriate one-coordinate chart exists and the test is
nonzero on the normalized primitive line.
-/

open Matrix Finset
open scoped Matrix symmDiff
namespace FastLDMI.Polar
noncomputable section
variable {V K : Type} [Fintype V] [DecidableEq V] [Field K]
  {P R : Rep V K} {J : Finset V} {u v : H V → K} {r : V → K} {h i : V}

def Tests (P : Rep V K) (h : V) (r : V → K) :=
  ∀ u, On P u → Y h u = 0 → r ⬝ᵥ X h u = 0 → u = 0

theorem Same.tests (e : Same P R) (h : V) (r : V → K) : Tests P h r ↔ Tests R h r := by
  simp only [Tests,e.on_iff]

theorem On.sub (x : On P u) (y : On P v) : On P (u-v) := by
  obtain ⟨a,rfl⟩ := x
  obtain ⟨b,rfl⟩ := y
  exact ⟨a-b,mulVec_sub ..⟩

theorem On.smul (x : On P u) (t : K) : On P (t • u) := by
  obtain ⟨a,rfl⟩ := x
  exact ⟨t • a,mulVec_smul ..⟩

theorem on_polar (p : Plane P) (x : On P u) (y : On P v) (h : V) :
    X h u ⬝ᵥ Y h v + X h v ⬝ᵥ Y h u = 0 := by
  obtain ⟨a,rfl⟩ := x
  obtain ⟨b,rfl⟩ := y
  exact p.polar _ _ _

theorem On.erase (e : Shows P J) (x : On P u) (z : top J u = 0) : u = 0 := by
  obtain ⟨a,rfl⟩ := x
  rw [shows_iff.mp e a z,mulVec_zero]

theorem over (p : Plane P) (e : Even P) (h : V) :
    ∃ u, On P u ∧ Y h u = 0 ∧ u ≠ 0 := by
  by_contra g
  have w : Shows P {h} := by
    apply shows_iff.mpr
    intro a z
    have f : Y h (P *ᵥ a) = 0 := by
      ext j
      have k := congrFun z j
      by_cases y : j = h <;>
        simpa [top,Y,bot,other,spot,flat,y] using k
    have r : P *ᵥ a = 0 := by by_contra n; exact g ⟨_,⟨a,rfl⟩,f,n⟩
    exact p.inj (r.trans (mulVec_zero _).symm)
  simpa using e _ w

theorem Tests.single (t : Tests P h r) (p : Plane P) (x : On P u)
    (z : Y h u = 0) (n : X h u i ≠ 0) : Shows P (pattern i h) := by
  apply shows_iff.mpr
  intro a ok
  let v := P *ᵥ a
  have y : On P v := ⟨a,rfl⟩
  have m := (single_pattern i h).top_zero_iff.mp ok
  have w : Y h v = 0 := by
    have q := on_polar p x y h
    rw [z,dotProduct_zero,add_zero,dotProduct,sum_eq_single i] at q
    · ext j
      by_cases d : j = i
      · subst j; exact (mul_eq_zero.mp q).resolve_left n
      exact m.2 _ d
    · exact fun j _ d => by rw [show Y h v j = 0 from m.2 _ d,mul_zero]
    · simp
  have nz : r ⬝ᵥ X h u ≠ 0 := by
    intro f
    have b := t _ x z f
    exact n (b ▸ rfl)
  let k := (r ⬝ᵥ X h v) / (r ⬝ᵥ X h u)
  have eq : v - k • u = 0 := by
    apply t _ (y.sub (x.smul _))
    · change Y h v - k • Y h u = 0
      rw [w,z,smul_zero,sub_zero]
    · change r ⬝ᵥ (X h v - k • X h u) = 0
      unfold k; rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ nz,sub_self]
  have f : X h v i = k * X h u i := congrArg (fun w => X h w i) (sub_eq_zero.mp eq)
  rw [show X h v i = 0 from m.1] at f
  have zero := (mul_eq_zero.mp f.symm).resolve_right n
  rw [zero,zero_smul,sub_zero] at eq
  exact p.inj (eq.trans (mulVec_zero _).symm)

theorem Tests.has_single (t : Tests P h r) (p : Plane P) (e : Even P) :
    ∃ J i, Single h J i ∧ Shows P J := by
  obtain ⟨u,x,z,n⟩ := over p e h
  have ex : ∃ i, X h u i ≠ 0 := by
    by_contra ne
    have k : X h u = 0 := funext fun i => by by_contra f; exact ne ⟨i,f⟩
    exact n (pair_xy h _ _ k z)
  obtain ⟨i,y⟩ := ex
  exact ⟨_,i,single_pattern i h,t.single p x z y⟩

theorem Shows.primitive (w : Shows P J) (p : Plane P) (e : Single h J i) :
    On P (put (flat h) (stem i (slope P J)) 0) := by
  have y := Same.norm w
  rw [w.norm_graph] at y
  exact y.of_on (stem_on e (w.alt p))

theorem from_line (w : Shows P J) (e : Single h J i)
    (x : On P u) (z : Y h u = 0) (n : X h u i = 1) (b : r ⬝ᵥ X h u ≠ 0) :
    Tests P h r := by
  intro v y f q
  let k := X h v i
  have a : top J (v - k • u) = 0 := by
    apply e.top_zero_iff.mpr
    constructor
    · change X h v i - k * X h u i = 0
      rw [n,mul_one]; exact sub_self _
    · intro j _
      change Y h v j - k * Y h u j = 0
      rw [f,z,Pi.zero_apply,mul_zero,sub_zero]
  have d := sub_eq_zero.mp ((y.sub (x.smul k)).erase w a)
  have g : X h v = k • X h u := congrArg (X h) d
  rw [g,dotProduct_smul,smul_eq_mul] at q
  rw [d,(mul_eq_zero.mp q).resolve_right b,zero_smul]

theorem Shows.test_iff (w : Shows P J) (p : Plane P) (e : Single h J i) :
    Tests P h r ↔ r ⬝ᵥ stem i (slope P J) ≠ 0 := by
  let u := put (flat h) (stem i (slope P J)) 0
  have x : On P u := w.primitive p e
  have z : Y h u = 0 := bot_put ..
  have v : X h u = stem i (slope P J) := top_put ..
  have n : X h u i = 1 := by rw [v,stem_cell,(w.alt p).diag,if_pos rfl,add_zero]
  rw [← v]
  refine ⟨fun t b => ?_,from_line w e x z n⟩
  rw [t _ x z b] at n
  exact zero_ne_one n

end
end FastLDMI.Polar
