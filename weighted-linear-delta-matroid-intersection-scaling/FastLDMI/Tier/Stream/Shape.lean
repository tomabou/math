import FastLDMI.Tier.Stream.Program

/-! # Height, width and length of a compiled stream -/

open Matrix Finset LDMI Sum
open scoped Matrix symmDiff
namespace FastLDMI.Tier.Stream
open Polar Arbor Traverse Pulse
noncomputable section
variable {V K : Type} [DecidableEq V] [Fintype V] [Field K]
  {P P₀ : Book V K} {M N A : Polar.Change V K} {Y Z : Bin V K}
  {i j h : V} {l : ℤ} {f : V → K} {B : Bed V K} {c : V → Twig V K}
  {a b p q : ℕ} {x y : State V K} {t : Policy} {z : Traverse.View V K}
  {r : Axis V} {D : Disk V K} {v : Batch.Frame V K} {s : Entry V K}
  {es : List (Entry V K)}

open MM MM.Schur Polar.Frontier
variable {m n k H : ℕ} {e : V ≃ Fin m} {u w : Fin n}
  {G : Sq K (m+n)} {xs ys : Material.Program K (m+n)}

open Material

variable {F : Jobs V K k} {i₀ j₀ : Fin k}

structure Bound (r : Axis V) (e : V ≃ Fin m) (F : Jobs V K k)
    (j : ℕ) (xs : Queue K m k) : Prop where
  regular : ∀ i ∈ xs, i.Regular
  width : Material.width xs = j + breadth xs
  breadth : Material.breadth xs ≤ 4*∑ i ∈ Stream.setOf k j, (F i).charge.1
  length : xs.length ≤ (∑ i ∈ Stream.setOf k j, (F i).charge.2)+
    (∑ i ∈ Stream.setOf k j, pairs r (F i))+6*j
  active : ∀ a, frequency xs a =
    ∑ i ∈ Stream.setOf k j, flagged (area (k+k) e (F i) a)

theorem body_shape (r : Axis V) (e : V ≃ Fin m) (a : ∀ i, Good (F i))
    (d : ∀ i, Packed e (F i)) (j : ℕ) (h : j ≤ k) :
    Bound r e F j (body r e F j h) := by
  induction j with
  | zero =>
    constructor <;> simp [body,frequency,Material.width,breadth,set_zero]
  | succ j ih =>
    let i : Fin k := ⟨j,h⟩
    obtain ⟨u,v,p,q,w⟩ := ih (Nat.le_of_succ_le h)
    have z : Shape r e (F i) (slice r e F i) := tick_shape r e (a i) (d i) _ _
    rw [body]
    constructor
    · intro f g
      exact (List.mem_append.mp g).elim (z.regular f) (u f)
    · rw [width_append,breadth_append,v,z.width]; dsimp only [i]; omega
    · rw [breadth_append,sum_step _ i]
      have t := z.broad
      change Material.breadth (slice r e F i) + _ ≤ _
      dsimp only [i] at t ⊢
      omega
    · rw [List.length_append,sum_step _ i,sum_step _ i]
      have t := z.length
      change (slice r e F i).length + _ ≤ _
      dsimp only [i] at t ⊢
      omega
    intro b
    rw [frequency_append,z.active,w,sum_step _ i]

theorem sum_get {I R : Type} [AddCommMonoid R] (l : List I) (f : I → R) :
    ∑ i, f (l.get i) = (l.map f).sum := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [← List.map_ofFn]
  simp

theorem measure (r : Axis V) (w : Walk t y p q es x a b) (e : V ≃ Fin m)
    (u : ∀ s ∈ es, Packed e s) (v : Stream.Reach V t H) :
    let ys := (stream r e es.get).val
    Legal ys H ∧ Material.width ys = es.length + breadth ys ∧
      breadth ys ≤ 4*(a-p) ∧ ys.length ≤ (b-q)+m^2+6*es.length := by
  rw [stream_val]
  obtain ⟨g,d,f,l,h⟩ := body_shape r e (fun i => Path.records w _ (es.get_mem i))
    (fun i => u _ (es.get_mem i)) es.length le_rfl
  rw [set_all,sum_get es (fun s => s.charge.1)] at f
  rw [set_all,sum_get es (fun s => s.charge.2),sum_get es (pairs r)] at l
  have k : Fintype.card V = m := (Fintype.card_congr e).trans (Fintype.card_fin m)
  have t := Path.total w r
  rw [k] at t
  have j := w.paid
  refine ⟨⟨g,?_⟩,d,by omega,by omega⟩
  intro i
  rw [h,set_all]
  by_cases a : i.val < m
  · simpa only [area,dif_pos a,flagged,decide_eq_true_eq,
      sum_get es (fun s => if e.symm ⟨i.val,a⟩ ∈ s.item.scope then 1 else 0),visits]
      using Path.height w v (e.symm ⟨i.val,a⟩)
  simp [area,a,flagged]

end
end FastLDMI.Tier.Stream
