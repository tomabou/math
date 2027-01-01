import FastLDMI.Tier.Stream.Shape

/-! # Total charge to visits, withdrawn columns, and withdrawn areas -/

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


open TimeSplit Sweep
variable {ε C : ℝ} {d : Bank} {u₀ M₀ : ℕ}

def issuePrice (m a b : ℕ) := 16384*((m+1)*(m+1+a)+b)

omit [Field K] in
theorem fee_total (r : Axis V) (m : ℕ) (F : Jobs V K k) :
    3+(∑ i, fee r m k (F i)) =
      3+k*32+2304*((m+(k+k)+1)*(k+∑ i, (F i).charge.1)+
        (∑ i, (F i).charge.2)+∑ i, pairs r (F i)) := by
  unfold fee
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,sum_add_distrib,
    ← Finset.mul_sum,sum_add_distrib]
  simp
  ring

theorem issue_price (r : Axis V) (e : V ≃ Fin m) (w : Walk t y p q es x a b) :
    (stream r e es.get).time ≤ issuePrice m (a-p) (b-q) := by
  refine (stream_time r e es.get).trans ?_
  rw [fee_total,sum_get es (fun s => s.charge.1),
    sum_get es (fun s => s.charge.2),sum_get es (pairs r)]
  have i : es.length ≤ m := by
    have t := w.length.trans (Unroll.count_le _)
    rw [← r.length_eq,axis_length r e] at t; omega
  obtain ⟨j,l⟩ := w.paid
  rw [j,l,Nat.add_sub_cancel_left,Nat.add_sub_cancel_left]
  have z := Path.total w r
  rw [← r.length_eq,axis_length r e] at z
  have p := Nat.mul_le_mul (show m+(es.length+es.length)+1 ≤ 3*(m+1) by omega)
    (show es.length+(es.map fun s => s.charge.1).sum ≤
      m+1+(es.map fun s => s.charge.1).sum by omega)
  unfold issuePrice
  let L := (m+1)*(m+1+(es.map fun s => s.charge.1).sum)
  have u : m+1 ≤ L := Nat.le_mul_of_pos_right _ (by omega)
  have d : m^2 ≤ L := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.mul_assoc 3] at p
  unfold L at d u
  omega

def materialPrice (C ε : ℝ) (m k u M a b : ℕ) :=
  let n := Material.scale (GridSize m k)
  9*Material.price C ε n*(n*u+M*(4*a)) + 600*(b+m^2+6*k)+16

theorem material_price (r : Axis V) (e : V ≃ Fin m) (w : Walk t y p q es x a b)
    (u : ∀ s ∈ es, Packed e s) (v : Stream.Reach V t H)
    (z : Regime d ε C H (Material.scale (GridSize m es.length)) u₀ M₀) (r₀ : u₀ ≤ M₀)
    {G : Sq K (GridSize m es.length)} (g : Alt G) :
    let xs := (stream r e es.get).val
    (materialize d H G xs).value = applyList G xs ∧
    (materialize d H G xs).cost ≤ materialPrice C ε m es.length u₀ M₀ (a-p) (b-q) := by
  obtain ⟨j,p,q,c⟩ := measure r w e u v
  have l := Material.process z g j r₀ (L:=1) (by rw [p]; unfold GridSize; omega)
  exact ⟨l.1,l.2.trans (Nat.add_le_add_right (Nat.add_le_add
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ q) _))
    (Nat.mul_le_mul_left _ c)) _)⟩

def process (r : Axis V) (e : V ≃ Fin m) (d : Bank) (H : ℕ) (es : List (Entry V K))
    (G : Sq K (GridSize m es.length)) := do
  let f ← vector es
  let z ← stream r e f
  invoke (materialize d H G z)

theorem paid (r : Axis V) (e : V ≃ Fin m) (w : Walk t y p q es x a b)
    (u : ∀ s ∈ es, Packed e s) (v : Stream.Reach V t H)
    (z : Regime d ε C H (Material.scale (GridSize m es.length)) u₀ M₀) (r₀ : u₀ ≤ M₀)
    {G : Sq K (GridSize m es.length)} (g : Alt G) :
    let b₀ := Stream.process r e d H es G
    b₀.val = applyList G (body r e es.get es.length le_rfl) ∧
      b₀.time ≤ 7+es.length*7+issuePrice m (a-p) (b-q)+
        materialPrice C ε m es.length u₀ M₀ (a-p) (b-q) := by
  obtain ⟨i,j⟩ := material_price r e w u v z r₀ g
  have p := issue_price r e w
  simp only [Stream.process,bind_time,bind_val,vector_val,vector_time,invoke_time,invoke_val]
  exact ⟨by rw [i,stream_val],by omega⟩

end
end FastLDMI.Tier.Stream
