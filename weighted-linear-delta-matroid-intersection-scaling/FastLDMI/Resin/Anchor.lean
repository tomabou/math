import FastLDMI.Resin.Form

open Matrix Finset LDMI
open scoped Matrix
namespace FastLDMI.Resin
open Global.Finder Jet
noncomputable section

variable {V K : Type} [Field K] {i j h k : V} {x : V → K}
    {s : Slots V} {q : V → ℤ} {J : List V} {u : Record V K}
    {l m n a b : ℕ} {z y : Rod V K} {D E : List (Rod V K)}

variable {O : Layout V K} {e : Note V K} {W T : List (Note V K)}
    {R S : (V → K) → Prop}

variable {r t : Tip K} {ξ : ℕ → K}


variable [DecidableEq K]

def enable (e : Note V K) := if e.coeff = 0 then none else e.arm

def select (e : Note V K) (r : Tip K) : Tip K :=
  if r.factor = 0 then ⟨e.key,1⟩ else r

def advance (e : Note V K) (r : Tip K) : Tip K := ⟨r.key,r.factor*e.jump⟩

def gain (e : Note V K) (r : Tip K) := -(e.coeff / r.factor)

theorem select_live (e : Note V K) (r : Tip K) : (select e r).factor ≠ 0 := by
  by_cases q : r.factor = 0 <;> simp [select,q]

variable {v : Link O R S e a b}
include v
namespace Link

theorem select_ok (y : Holds O R a r) : Holds O R a (select e r) := by
  unfold select
  split
  · intro _ x _
    simp [v.key]
  exact y

theorem step (y : Holds O R a r) : Holds O S b (advance e r) := by
  intro q x w
  have t := left_ne_zero_of_mul (show r.factor * e.jump ≠ 0 from q)
  rw [advance]
  simp only [y t x (v.shrink x w),v.jump x w,mul_assoc]

theorem previous (y : Holds O R a r) (g : Trail O S b W) (t : Ready O W D)
    (k : carry O (advance e r) D) : carry O r D := by
  intro n
  by_cases h : e.jump = 0
  · right
    intro z m x p
    have u := g.back (t.good z m).start p
    rw [y n _ (v.shrink x u),v.jump x u,h,zero_mul,mul_zero]
  exact k (mul_ne_zero n h)

theorem form (y : Holds O R a r) (l : r.factor ≠ 0) (p : e.arm = some i) (x : V → K)
    (b₀ : O.past i x) :
    O.done i x ↔ x i + gain e r * O.src x r.key = 0 := by
  obtain ⟨rfl,rfl,m,_⟩ := v.visible i p
  rw [m x b₀,y l x b₀,gain,neg_mul,←mul_assoc,div_mul_cancel₀ _ l,←sub_eq_add_neg,sub_eq_zero]

theorem hue (y : Holds O R a r) (l : r.factor ≠ 0) (c : tint O)
    (p : e.arm = some i) (g : e.coeff ≠ 0) : O.q i = O.price r.key := by
  obtain ⟨rfl,rfl,m,k,z⟩ := v.visible i p
  obtain ⟨x,b₀,x₀⟩ := k g
  let x' := Drift.shade O.q (O.q i) x
  have a₀ : x' i ≠ 0 := by simpa [x',Drift.shade] using x₀
  have w := z x b₀
  have t := v.shrink _ w
  apply c x r.key (O.q i)
  rw [y l _ t]
  exact mul_ne_zero l (right_ne_zero_of_mul
    (ne_of_eq_of_ne ((m _ t).mp w).symm a₀))
end Link


end
end FastLDMI.Resin
