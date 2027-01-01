import FastLDMI.Platter.Resolve

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Platter
open Global Global.Finder Polar Bundle Arms Arbor Scaling Small
noncomputable section
set_option synthInstance.maxSize 1800
variable {V U K : Type} [Fintype V] [DecidableEq V] [Field K]
    [Fintype U] [DecidableEq U]
    {P : Input V K} {L A B : Matrix V V K} {x : Bed V K} {X : Store V K}
    {m : V → V} {h i j : V} {e : U → V} {k : U}
    {Y : Badge.Info V K} {Z : V → Badge.Info V K} {H D : Finset V}
    {z : V → Spoke.Cell V K} {u : Record U K} {v : Axis V} {a : Axis U}
    {N M R γ b c t n f : ℕ} {ε : ℝ}
    {Y' W : Badge.Info V K} {T : Matrix U U K} {w : V → Spoke.Writer V}

/-- Replace one class in the semantic record. During execution only
the table of contacts, heights and supporting-set readers are changed. -/
def patch (m : V → V) (h : V) (Y W : Badge.Info V K) : Badge.Info V K where
  price i := if m i = h then W.price i else Y.price i
  height i := if m i = h then W.height i else Y.height i
  output i := if m i = h then W.output i else Y.output i
  physical := Matrix.of fun i => if m i = h then W.physical i else Y.physical i
  transform := Matrix.of fun i => if m i = h then W.transform i else Y.transform i
  grade := Matrix.of fun i => if m i = h then W.grade i else Y.grade i

def Agree (m : V → V) (h : V) (Y W : Badge.Info V K) :=
  ∀ i, m i = h → Y.height i = W.height i ∧ Y.output i = W.output i ∧
    Y.physical i = W.physical i ∧ Y.transform i = W.transform i ∧ Y.grade i = W.grade i

theorem here : Agree m h (patch m h Y W) W := by
  intro i p
  exact ⟨if_pos p,if_pos p,if_pos p,if_pos p,if_pos p⟩

theorem away (n : j ≠ h) : Agree m j (patch m h Y W) Y := by
  intro i p
  have t : m i ≠ h := p ▸ n
  exact ⟨if_neg t,if_neg t,if_neg t,if_neg t,if_neg t⟩

namespace Agree
variable (a₀ : Agree m h Y W)
include a₀

theorem read (r : Span (region All m h) e) : Y.read e = W.read e := by
  have t : Y.height ∘ e = W.height ∘ e := funext fun i => (a₀ _ (r.mem i).2).1
  have z : Y.grade.submatrix e e = W.grade.submatrix e e :=
    Matrix.ext fun i j => congrFun (a₀ _ (r.mem i).2).2.2.2.2 (e j)
  unfold Badge.Info.read
  rw [t,z]
  congr 1
  funext i
  rw [(a₀ _ (r.mem i).2).2.1]

theorem marks (v : Spoke.Marks (part univ m h) h W.output n (w h)) :
    Spoke.Marks (part univ m h) h Y.output n (w h) := by
  intro i p b x
  rw [(a₀ _ (mem_part.mp p).2).2.1]
  exact v _ p b x

end Agree

theorem Site.transfer (d : Site P x L h Y) (z : Agree x.m h Y' Y) :
    Site P x L h Y' := by
  constructor
  · intro i p j n
    have a := z i p.2
    rw [a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2]
    exact d.contained i p j n
  intro U _ _ e s k r
  rw [z.read s]
  exact d.correct s k r

theorem Showing.patch (d : Showing P x L Y) (q : Site P x L h W) :
    Showing P x L (patch x.m h Y W) := by
  intro j p
  by_cases r : j = h
  · subst j
    exact q.transfer here
  exact (d j p).transfer (away r)

def board (x : Bed V K) (Y : Badge.Info V K) := gram Y.grade (tight x.q x.B)

theorem Showing.off (d : Showing P x L Y) (s : Surface P All x L)
    (q : x.m i = x.m j) : board x Y i j = 0 := by
  rw [board,← d.rows s]
  apply (d.shelf s).no_inside _ i j q
  intro i j n
  have e : x.B i j = 0 := by
    change x.B.submatrix id id i j = _
    rw [s.contact (Span.all V)]
    exact if_pos (name_eq.mp n)
  simp [tight_apply,e]

end
end FastLDMI.Platter
