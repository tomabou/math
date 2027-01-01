import FastLDMI.Summit.Fees

open Matrix Finset LDMI LDMI.Check Sum
open scoped Matrix symmDiff
namespace FastLDMI.Summit
open Polar Arbor Global Global.Marked Pulse
noncomputable section
variable {T I K : Type} [Fintype T] [Fintype I] [DecidableEq T] [DecidableEq I] [Field K]
    {A : Mat (Axes T I) K} {y : Numeric.Face T I K} {F Q : Chart T I K}
    {X Y Z : Store (Axes T I) K} {L J G H : Square T I K}
    {N M u R τ β fee n : ℕ} {kern : MM.Kernels} {v : Axis (Axes T I)}
    {t : Finset T} {d : Finset I}
    {ε b c : ℝ} {m i : ℕ} {data : Label m i}
variable [DecidableEq K]


def watch (kern : MM.Kernels) (v : Axis (Axes T I)) (M R : ℕ)
    (X : Store (Axes T I) K) (G : Square T I K) (_ : Mat (Axes T I) K)
    (_ : Finset T) (p q : Pay T I) : Pulse (Marked.State T I K) := do
  let μ ← pairs v
  let D ← all v
  Dell.run kern v M R D μ p q X G

def flat (β R M n : ℕ) := 100*(n+1)+Hill.coeff β R*(M^3*(M+n))


theorem relocate {p s : Pulse (Marked.State T I K)} {a b : ℕ}
    (r : p.val = s.val) (t₀ : p.time ≤ a+s.time)
    (h : Paid M R τ X Q J s b) : Paid M R τ X Q J p (a+b) := by
  constructor
  · rw [r]; exact h.matrix
  · rw [r]; exact h.normal
  · rw [r]; exact h.shift
  rw [r]
  exact (show ∀ x y q e a b : ℕ, x ≤ a+y → y+q ≤ e+b → x+q ≤ e+(a+b) by
    intros;omega) _ _ _ _ _ _ t₀ h.elapsed

theorem watch_le (v : Axis (Axes T I)) :
    (pairs v).time+1+((all v).time+1) ≤ 100*(v.len+1) := by
  have hp := (pairs_ok v).2
  have ha := (all_ok v).2
  omega

theorem watch_ok (p : Glen.Plan kern K v M β R) (a : Prepared M R y.chart X L) :
    let Q := (y.watch univ).chart
    let z := watch kern v M R X (table y.chart L) y.chart.mat y.chart.live
      (plant y.chart).pay (plant Q).pay
    ∃ J, RiseStep y.chart Q X z.val.1 L J ∧ Paid M R (Hill.boost β R) X Q J z (flat β R M v.len) := by
  have sw := whole (observed y) (by simp) a.alt a.forest a.normal a.bound (.inr Subset.rfl)
  have f := Hill.any p a.forest a.alt
  obtain ⟨N,k,d,h⟩ := Hill.finish p sw (A:=table y.chart L) rfl f
    (fun w => Hill.any p w.repair.new a.alt)
  let r := Dell.run kern v M R univ (plant y.chart).mate (plant y.chart).pay
    (plant (y.watch univ).chart).pay X (table y.chart L)
  let s := watch kern v M R X (table y.chart L) y.chart.mat y.chart.live
    (plant y.chart).pay (plant (y.watch univ).chart).pay
  have val : s.val = r.val := by
    simp only [s,watch,bind_val,(pairs_ok v).1,(all_ok v).1]
    rfl
  have tm : s.time ≤ 100*(v.len+1)+r.time := by
    simp only [s,watch,bind_time,bind_val,(pairs_ok v).1,(all_ok v).1]
    rw [← Nat.add_assoc]
    exact Nat.add_le_add_right (watch_le v) _
  have e : Hill.package M (univ : Finset (Axes T I)) = M^3*(M+v.len) := by
    rw [Hill.package,card_univ,v.length_eq]
  rw [e] at h
  refine ⟨N,?_,relocate val tm ⟨d,k.normal,k.shift,h⟩⟩
  change RiseStep _ _ _ s.val.1 _ _
  rw [val]
  exact ⟨k.repair,k.roots,k.single⟩

end
end FastLDMI.Summit

