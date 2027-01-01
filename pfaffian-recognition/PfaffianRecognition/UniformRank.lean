import PfaffianRecognition.UniformScore

/-!
# The two searches used by bounded-rank maximization

Only the fixed support thresholds and the two fixed test families affect
the nesting of the loops. Each numerical score bound is a header.
-/
noncomputable section
set_option autoImplicit false
namespace Pfaffian.Template
open BoundedRank WS
open scoped Classical
local instance : Height Bit := trivialHeight Bit

variable {F : Type} [Field F] [Height F] {R : Dim → Type}
  {B : ∀ i, Backend F Bit (R i)}
  {m g : Dim → ℕ} {d : ℕ}

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

variable {n : Dim → ℕ}

theorem tree_option {X Y Z R : Type} [Carrier F X] [Carrier F Y] [Carrier F Z]
    {P : X → Prop} {f : X → Option Y} {y : X → Z} {z : X × Y → Z} {a b c : ℕ}
    (A : Backend F Bit R) (h : Cert F P f a)
    (no : Cert F (fun x => P x ∧ f x = none) y b)
    (yes : Cert F (fun q : X × Y => P q.1 ∧ f q.1 = some q.2) z c) :
    tree A (h.optCase no yes) =
      .pair (.tag .optCase) (.pair (tree A h) (.pair (tree A no) (tree A yes))) := rfl

theorem card_fin (hn : PBound Dim.size n) :
    PBound Dim.size (fun i => Fintype.card (Fin (n i))) := by
  simpa only [Fintype.card_fin] using hn

theorem fixed_at (s : Fixed B) (hm : PBound Dim.size m) (w : Budget d)
    (H Z : Dim → ℕ) :
    Uniform fun i => tree (B i) (certAt (n := m i) w (H i) (Z i)) := by
  have hc : PBound Dim.size (fun i => Fintype.card (Row d (m i))) := by
    simpa only [Row,Fintype.card_prod,Fintype.card_fin] using hm.mul (.const d)
  have hs := fixed_score s hm w (fun i => probeHeight d (m i) (H i) (Z i))
  cases s
  trace_tree

theorem fixed_climb (s : Fixed B) (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    (w : Budget d) (L : ℕ) (H Z G : Dim → ℕ) :
    Uniform fun i => tree (B i) (certClimb (n := m i) (g := g i) w L (H i) (Z i) (G i)) := by
  have ha := fixed_at s hm w H Z
  have hb := fixed_at s hm w H (fun i => Z i+G i+1)
  simp only [certClimb,tree_congr,tree_option]
  refine Uniform.pair (.tag _) (.pair ?_ ?_)
  · apply find_fixed s hm hg <;> cases s <;> trace_tree
  · cases s
    trace_tree

theorem fixed_saturate (s : Fixed B) (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    (w : Budget d) (L : ℕ) (H G : Dim → ℕ) :
    Uniform fun i => tree (B i) (certSaturate (n := m i) (g := g i) w L (H i) (G i)) := by
  have ha := fixed_climb s hm hg w L H (fun i => count w (m i) * (G i+1)) G
  have hb := pbound_count w hm
  cases s
  trace_tree

open Algorithm

theorem fixed_select (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (hg : PBound Dim.size g)
    (L : ℕ) (H G W : Dim → ℕ) :
    Uniform fun i => tree (B i)
      (certSelect (r := n i) (c := n i) (n := m i) (g := g i) L (H i) (G i) (W i)) := by
  have hc := card_fin hn
  simp only [certSelect,tree_option]
  refine Uniform.pair (.tag _) (.pair ?_ ?_)
  · apply find_fixed s hm hg <;> cases s <;> trace_tree
  · cases s
    trace_tree

theorem fixed_iterate (s : Fixed B) (hn : PBound Dim.size n)
    (hm : PBound Dim.size m) (hg : PBound Dim.size g) (w : Budget d)
    (L : ℕ) (H G : Dim → ℕ) :
    Uniform fun i => tree (B i)
      (certIterate (r := n i) (c := n i) (n := m i) (g := g i) w L (H i) (G i)) := by
  have hc := card_fin hn
  let X (i : Dim) := reach w (m i) (G i) (n i)
  have a := fixed_select s hn hm hg L H G (fun i => X i + shiftSize w (m i) (G i) + 1)
  have b := fixed_saturate s hm hg w L
    (fun i => arrayHeight (n i) (n i) (m i) (H i) (X i)) G
  cases s
  trace_tree

end Pfaffian.Template
