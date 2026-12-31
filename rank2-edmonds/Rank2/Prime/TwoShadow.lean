import Rank2.Prime.FieldBits

/-! Matching a directed word after solving the edge potentials in characteristic two. -/
set_option autoImplicit false
noncomputable section
namespace Rank2.Prime
open Rank2.Internal Transfer Pencil
open scoped PowerSeries

variable {m : ℕ} {K : Type} [Field K]
    {s : Support m} {t x : Fin m → K} {i j k l : Fin m}
    {a : Left m K} {b : Right m K} {C D : Mid m K} {W : Cells m K} {F G : Frames m K}
    {S : Mid m (Ext K)}
variable {f g r u v w : Fin m → K} {Z : Cells m K}

open scoped Matrix
variable {p q : Fin m → Fin m}
variable {c : K}

namespace Two
open scoped Classical

theorem orient (ht : (2:K) = 0) (hm : Magnitude W r c)
    {z : Fin m × Bool → ℕ} (h : Naji.Word (Edge W) z) : Chord.Orientation W z r c := by
  refine ⟨h,hm.site,hm.common,?_,?_⟩
  · intro i j hn
    simp [char_sq ht (hm.off hn),sign,ht]
  · intro i j e
    simp [edge ht hm e,sign,ht]

structure Agreement (W : Cells m K) (r t : Fin m → K) (z : Fin m × Bool → ℕ)
    (u : Fin m → K) (a : K) : Prop where
  word : Naji.Word (Edge W) z
  off : ∀ ⦃i j⦄, Far W i j → slot W r j i + 1 - digit K (Chord.labels z i j) = u i
  on : ∀ ⦃i j⦄, Edge W i j →
    slot W r i j + t i - digit K (Chord.labels z i j) = u i + u j + a

theorem agree (hh : Naji.Homogeneous) (hc : Naji.Circle) (hg : Naji.Prime (Edge W))
    (ht : (2:K) = 0) (hf : Naji.Eqns (Edge W) (β W r t) 1) :
    ∃ z u a, Agreement W r t z u a := by
  obtain ⟨z,hz⟩ := field_circle hg hc ht hf
  have ha := hf.sub (field_solution ht (Chord.valid hz))
  rw [sub_self] at ha
  obtain ⟨u,a,off,on⟩ := hh hg ha
  refine ⟨z,u,a,hz,?_,?_⟩
  · intro i j hn
    have e : ¬Edge W i j := fun e => e hn.2
    simpa only [at_far e] using off i j hn.1 e
  intro i j e
  simpa only [at_edge e] using on i j e

variable {z : Fin m × Bool → ℕ} {a : K}

theorem Agreement.shadow (h : Agreement W r t z u a) (hw : Standard W)
    (ht : (2:K) = 0) (hm : Magnitude W r c) : Shadow W := by
  apply (orient ht hm h.word).shadow hw (fun j => r j * u j)
    (fun i => (t i - u i - a) * (c / r i))
  intro i j hn
  have hi := hm.site i
  have hj := hm.site j
  have hc := hm.common
  by_cases e : Edge W i j
  · have he := h.on e
    rw [slot] at he
    have hp : digit K (Chord.labels z j i) - 1 = digit K (Chord.labels z i j) := by
      have h' := Chord.pair K h.word e
      linear_combination h' - digit K (Chord.labels z i j) * ht
    rw [hp,edge ht hm e]
    field_simp at he ⊢
    linear_combination he
  have h' : Far W j i := hw.sym ⟨hn,not_not.mp e⟩
  have he := h.off h'
  rw [slot] at he
  rw [not_not.mp e,zero_mul,sub_zero]
  field_simp at he
  linear_combination he

end Two

end Rank2.Prime
